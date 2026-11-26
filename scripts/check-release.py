"""Check the pinned G46 release, its Lean audit, and generated data."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
NAMESPACE = "OddZetaFour.G46."
MAIN = NAMESPACE + "exists_irrational_riemannZeta_seven_to_thirteen"
PILLARS = {
    MAIN,
    NAMESPACE + "Hpoly_det_eval",
    NAMESPACE + "pointwisePrimeGate",
    NAMESPACE + "Arithmetic.eventually_inv_content_le",
    NAMESPACE + "Analysis.eventually_abs_det_le",
    NAMESPACE + "Certificate.Analytic.Stage1B.fullCertificateChecked",
    NAMESPACE + "Certificate.arithmeticBudget_le",
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
TYPE = "∃ s ∈ ({7, 9, 11, 13} : Finset ℕ), Irrational ((riemannZeta (s : ℂ)).re)"
PRETTY_TYPE = "∃ s ∈ {7, 9, 11, 13}, Irrational (riemannZeta ↑s).re"
AUDIT_COUNT = 960
GENERATED_COUNT = 280
FROZEN_SHA256 = "a5985c7e6f8558a03aa440a417c5c555ce8f98adfb435c8a7de00211835704d3"
PNT_META_INSPECTORS = {
    "PNTDependency/src/Architect/CollectUsed.lean",
    "PNTDependency/src/Architect/Output.lean",
}


def lean_code(source):
    """Mask comments and strings while retaining line and token boundaries."""
    result = []
    i = depth = 0
    quoted = False
    while i < len(source):
        char = source[i]
        pair = source[i:i + 2]
        if depth and pair == "/-":
            depth += 1
            result.append("  ")
            i += 2
        elif depth and pair == "-/":
            depth -= 1
            result.append("  ")
            i += 2
        elif depth:
            result.append("\n" if char == "\n" else " ")
            i += 1
        elif quoted:
            if char == "\\" and i + 1 < len(source):
                result.append("  ")
                i += 2
            else:
                quoted = char != '"'
                result.append("\n" if char == "\n" else " ")
                i += 1
        elif pair == "/-":
            depth = 1
            result.append("  ")
            i += 2
        elif pair == "--":
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
        elif char == '"':
            quoted = True
            result.append(" ")
            i += 1
        else:
            result.append(char)
            i += 1
    return "".join(result)


def lean_files():
    for parent, directories, files in os.walk(ROOT):
        directories[:] = [name for name in directories if name not in {".git", ".lake"}]
        for name in files:
            if name.endswith(".lean"):
                yield Path(parent) / name


def check_frozen():
    digest = hashlib.sha256((ROOT / "g46/certificate.json").read_bytes()).hexdigest()
    if digest != FROZEN_SHA256:
        raise ValueError(f"Frozen certificate SHA-256 changed: {digest}")
    print(f"PASS frozen certificate SHA-256 {digest}")


def check_source_policy():
    forbidden = re.compile(r"\b(?:sorry|admit|native_decide|axiom|sorryAx|ofReduceBool)\b")
    files = list(lean_files())
    for path in files:
        name = path.relative_to(ROOT).as_posix()
        code = lean_code(path.read_text(encoding="utf-8-sig"))
        if name in PNT_META_INSPECTORS:
            # The vendored inspectors only quote this name to detect its use.
            code = re.sub(r"(?<!\x60)\x60\x60sorryAx\b", " " * 9, code)
        match = forbidden.search(code)
        if match:
            raise ValueError(f"{name}:{code.count(chr(10), 0, match.start()) + 1}: {match.group()}")
    print(f"PASS source policy ({len(files)} Lean files)")


def compact(text):
    return "".join(text.split())


def check_audit(log):
    source = lean_code((ROOT / "OddZetaFourAudit.lean").read_text(encoding="utf-8-sig"))
    declared = re.findall(r"(?m)^\s*#print axioms\s+(\S+)", source)
    expected = set(declared)
    if len(declared) != AUDIT_COUNT or len(expected) != AUDIT_COUNT:
        raise ValueError(f"Expected {AUDIT_COUNT} distinct #print axioms commands")
    if not PILLARS <= expected:
        raise ValueError(f"Unlisted pillars: {sorted(PILLARS - expected)}")
    if not re.search(rf"(?m)^#check[ \t]+{re.escape(MAIN)}[ \t]*$", source):
        raise ValueError("The audit must include a standalone #check of the main theorem")
    if compact(f"#check ({MAIN} : {TYPE})") not in compact(source):
        raise ValueError("The audit is missing the exact typed #check")

    text = log.read_text(encoding="utf-8-sig")
    if re.search(
        r"\b(?:error(?:\([^)\n]*\))?:|sorryAx\b|native_decide\b|Lean\.ofReduceBool\b)",
        text,
    ):
        raise ValueError("Lean audit output contains an error or a forbidden dependency")
    prefix = rf"(?m)^{re.escape(MAIN)}[ \t]*:[ \t]*"
    raw_types = re.findall(prefix + r"([^\n]+)", text)
    if not raw_types or any(compact(value) != compact(PRETTY_TYPE) for value in raw_types):
        raise ValueError(f"Unexpected or missing raw main theorem signature: {raw_types}")
    records = re.findall(
        r"(?m)^'([^'\n]+)' (?:does not depend on any axioms\.?"
        r"|depends on axioms:\s*\[([^\]]*)\])",
        text,
    )
    actual = {name: set(re.findall(r"[^,\s]+", values)) for name, values in records}
    if len(records) != len(actual) or set(actual) != expected:
        raise ValueError(
            f"Unexpected, missing or repeated audit records, "
            f"missing={sorted(expected - actual.keys())}, extra={sorted(actual.keys() - expected)}"
        )
    for name, axioms in actual.items():
        if axioms - STANDARD or (name in PILLARS and axioms != STANDARD):
            raise ValueError(f"{name} has unexpected axiom set: {sorted(axioms)}")
    print("PASS exact unconditional main theorem signature")
    print(f"PASS axiom policy ({len(actual)} audited declarations, {len(PILLARS)} exact triads)")
    check_source_policy()
    check_frozen()


def git_bytes(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args])


def check_dependencies():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    for package in manifest["packages"]:
        if package["type"] == "git":
            name = package["name"]
            path = ROOT / manifest["packagesDir"] / name
            head = git_bytes(path, "rev-parse", "HEAD").decode("ascii").strip()
            if head != package["rev"] or git_bytes(path, "status", "--porcelain"):
                raise ValueError(f"Unexpected checkout for {name}: {head}")
            print(f"PASS {name} {head} clean")
    vendor = ROOT / "PNTDependency"
    provenance = json.loads((vendor / "provenance.json").read_text(encoding="utf-8"))
    for entry in provenance["modules"]:
        data = (vendor / entry["path"]).read_bytes().replace(b"\r\n", b"\n")
        if hashlib.sha256(data).hexdigest() != entry["sha256"]:
            raise ValueError(f"Vendored dependency source mismatch: {entry['path']}")
    print(f"PASS {len(provenance['modules'])} vendored source hashes")
    check_frozen()


def cache_roots():
    packages = ("Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible",
                "LeanSearchClient", "ImportGraph")
    roots = set()
    for path in lean_files():
        code = lean_code(path.read_text(encoding="utf-8-sig"))
        for imports in re.findall(r"(?m)^[ \t]*(?:public |meta )?import[ \t]+([^\n]+)", code):
            roots.update(name for name in imports.split() if name.split(".")[0] in packages)
    if not roots:
        raise ValueError("No Mathlib cache roots found")
    print("\n".join(sorted(roots)))


def compare_git_blobs(paths):
    algorithm = git_bytes(ROOT, "rev-parse", "--show-object-format").decode("ascii").strip()
    blobs = {}
    for record in git_bytes(ROOT, "ls-files", "--stage", "-z").split(b"\0"):
        if record:
            metadata, name = record.split(b"\t", 1)
            mode, oid, stage = metadata.split()
            if stage == b"0" and mode in {b"100644", b"100755"}:
                blobs[name.decode("utf-8")] = oid.decode("ascii")
    for relative, data in paths.items():
        blob = b"blob " + str(len(data)).encode("ascii") + b"\0" + data
        if hashlib.new(algorithm, blob).hexdigest() != blobs.get(relative):
            raise ValueError(f"Generated bytes differ from the staged Git blob: {relative}")
    print(f"PASS {len(paths)} generated files also match the Git index blobs")


def regenerate(tracked):
    check_frozen()
    with tempfile.TemporaryDirectory(prefix="g46-regenerated-") as temporary:
        scratch = Path(temporary)
        (scratch / "g46").mkdir()
        for path in sorted((ROOT / "g46").glob("generate*.py")):
            shutil.copyfile(path, scratch / "g46" / path.name)
        shutil.copyfile(ROOT / "g46/certificate.json", scratch / "g46/certificate.json")
        shutil.copyfile(ROOT / "verify-certificate-g46.py", scratch / "verify-certificate-g46.py")
        subprocess.run(
            [sys.executable, "-I", "-S", "-B", "g46/generate.py", "--all"], cwd=scratch, check=True
        )
        paths = {path.relative_to(scratch).as_posix(): path.read_bytes()
                 for path in sorted(scratch.rglob("*.lean"))}
    if len(paths) != GENERATED_COUNT:
        raise ValueError(f"Expected {GENERATED_COUNT} generated Lean files, found {len(paths)}")
    differences = [path for path, data in paths.items()
                   if not (ROOT / path).is_file() or (ROOT / path).read_bytes() != data]
    if differences:
        raise ValueError("Generated byte differences:\n" + "\n".join(differences))
    print(f"PASS byte-identical regeneration of {len(paths)} Lean files")
    if tracked:
        compare_git_blobs(paths)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    audit = commands.add_parser("audit")
    audit.add_argument("log", type=Path, nargs="?", default=ROOT / "reports/axioms.log")
    commands.add_parser("sources")
    commands.add_parser("cache-roots")
    generated = commands.add_parser("regenerate")
    generated.add_argument("--tracked", action="store_true")
    args = parser.parse_args()
    try:
        if args.command == "audit":
            check_audit(args.log)
        elif args.command == "sources":
            check_dependencies()
        elif args.command == "cache-roots":
            cache_roots()
        else:
            regenerate(args.tracked)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"FAIL {error}\n")


if __name__ == "__main__":
    main()

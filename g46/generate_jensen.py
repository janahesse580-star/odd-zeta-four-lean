"""Generate Lean Jensen pilots, or gated shards, from the unchanged circle data."""

import argparse
from fractions import Fraction
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "OddZetaFour/G46/Certificate/Analytic/Generated"
NAMESPACE = "OddZetaFour.G46.Certificate.Analytic.Generated"
MODULE = "OddZetaFour.G46.Certificate.Analytic"
COORD_SCALE = 10**9
MASS_SCALE = 9999999998


def exact_scaled(value, scale):
    result = Fraction(value) * scale
    if result.denominator != 1:
        raise ValueError(f"{value} is not an exact multiple of 1/{scale}")
    return result.numerator


def circle_rows(geometry):
    for x, y, radius, mass in geometry:
        yield [*(exact_scaled(v, COORD_SCALE) for v in (x, y, radius)),
               exact_scaled(mass, MASS_SCALE)]


def header(imports):
    return "".join(f"import {name}\n" for name in imports) + f"\nnamespace {NAMESPACE}\n\n"


def write(name, text):
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / f"{name}.lean").write_text(text + f"\nend {NAMESPACE}\n",
                                    encoding="utf-8", newline="\n")


def jensen_partition(row_count):
    """Use the largest partition count that still gives eight rows each."""
    count = row_count // 8
    if count == 0:
        raise ValueError("too few Jensen rows for full shards")
    short, extra = divmod(row_count, count)
    if short < 8 or short + bool(extra) > 10:
        raise ValueError("cannot partition Jensen rows into shards of size 8 to 10")
    start = 0
    shards = []
    for i in range(count):
        width = short + (i < extra)
        shards.append((f"JensenFast{i:03}", f"jensenFast{i:03}", start, width))
        start += width
    return shards


def jensen_shard_source(value, start, width):
    imports = (MODULE + ".Generated.JensenIntData", MODULE + ".JensenFast")
    return (
        header(imports)
        + f"def {value}Lowers : List Int := (energyLowers.drop {start}).take {width}\n\n"
        + "set_option maxHeartbeats 0 in\n"
        + f"theorem {value}Checked :\n"
        + f"    checkFastJensenRows intCircles {start} {value}Lowers = true := by\n"
        + "  decide +kernel\n"
    )


def jensen_aggregate_source(shards):
    imports = tuple(f"{MODULE}.Generated.{name}" for name, _, _, _ in shards)
    suffix = [""] * len(shards)
    for i in range(len(shards) - 1, -1, -1):
        name = f"{shards[i][1]}Lowers"
        suffix[i] = name if i + 1 == len(shards) else f"{name} ++ ({suffix[i+1]})"
    lines = [
        header(imports).rstrip(),
        "",
        "private theorem jensenLowersCover :",
        f"    energyLowers = {suffix[0]} := by",
        "  rfl",
        "",
        "private theorem jensenCheckedAppend (i : Nat) (a b : List Int)",
        "    (h₁ : checkFastJensenRows intCircles i a = true)",
        "    (h₂ : checkFastJensenRows intCircles (i+a.length) b = true) :",
        "    checkFastJensenRows intCircles i (a ++ b) = true := by",
        "  rewrite [checkFastJensenRows_append]",
        "  exact Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩",
        "",
        "/-- All rows follow from the separate shard proofs. -/",
        "theorem allJensenRowsChecked : checkFastJensenRows intCircles 0 energyLowers = true := by",
        "  rewrite [jensenLowersCover]",
        "",
    ]
    last = len(shards) - 1
    lines.append(f"  have tail{last:03} := {shards[last][1]}Checked")
    for i in range(last - 1, -1, -1):
        _, value, start, _ = shards[i]
        lines += [
            f"  have tail{i:03} := jensenCheckedAppend {start} {value}Lowers",
            f"    ({suffix[i+1]}) {value}Checked tail{i+1:03}",
        ]
    lines += ["  exact tail000", "", "#print axioms allJensenRowsChecked"]
    return "\n".join(lines) + "\n"


def generate_all(row_count):
    shards = jensen_partition(row_count)
    for name, value, start, width in shards:
        write(name, jensen_shard_source(value, start, width))
    write("JensenFastAll", jensen_aggregate_source(shards))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=ROOT / "g46/certificate.json")
    parser.add_argument("--start", type=int, default=66)
    parser.add_argument("--count", type=int, default=8)
    parser.add_argument("--all", action="store_true",
                        help="also emit all pure-kernel shards and their aggregate")
    args = parser.parse_args()
    doc = json.loads(args.certificate.read_text(encoding="utf-8"))
    if doc["format"] not in ("g46-certificate-1", "g46-certificate-2") or doc["analytic"]["energy_panels"] != 1:
        parser.error("expected the frozen Jensen certificate")
    rows = list(circle_rows(doc["analytic"]["circles"]))
    end = args.start + args.count
    if not 0 <= args.start < end <= len(rows) or args.count > 10:
        parser.error("select at most ten consecutive pilot rows")
    data = header((MODULE + ".JensenInt", MODULE + ".Generated.Data"))
    data += "def intCircles : List IntCircle := [\n"
    data += ",\n".join("  ⟨" + ", ".join(map(str, row)) + "⟩" for row in rows)
    data += "\n]\n\n"
    data += "theorem intCircleEncoding : checkIntCircles circles intCircles = true := by\n"
    data += "  decide +kernel\n"
    write("JensenIntData", data)

    witness = f"(energyLowers.drop {args.start}).take {args.count}"
    for label, checker, extra in (
        ("Int", "checkIntEnergyRows", ()),
        ("Fast", "checkFastJensenRows", (MODULE + ".JensenFast",)),
    ):
        imports = (MODULE + ".Generated.JensenIntData", *extra)
        name = f"jensen{label}Pilot"
        pilot = header(imports)
        pilot += (f"def {name}Lowers : List Int := {witness}\n\n"
                  "set_option maxHeartbeats 0 in\n"
                  f"theorem {name} :\n"
                  f"    {checker} intCircles {args.start} {name}Lowers = true := by\n"
                  "  decide +kernel\n\n")
        if label == "Fast":
            pilot += "#print axioms fastLogConstantsChecked\n"
        pilot += f"#print axioms intCircleEncoding\n#print axioms {name}\n"
        write(f"Jensen{label}Pilot", pilot)

    if args.all:
        generate_all(len(rows))


if __name__ == "__main__":
    main()




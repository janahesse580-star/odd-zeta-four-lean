"""Generate Lean data and bounded certificate shards from the frozen G46 JSON."""

import argparse
from decimal import Decimal, ROUND_FLOOR, localcontext
from fractions import Fraction
import importlib.util
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "OddZetaFour/G46/Certificate/Analytic/Generated"
PILOTS = ROOT / "g46/pilots"
NAMESPACE = "OddZetaFour.G46.Certificate.Analytic.Generated"
IMPORT = "OddZetaFour.G46.Certificate.Analytic.Generated"
UNIT = 10**20


def rat(x):
    value = Fraction(x)
    if value.denominator == 1:
        return f"({value.numerator})"
    return f"({value.numerator} / {value.denominator})"


def row(values):
    return "⟨" + ", ".join(map(rat, values)) + "⟩"


def put(path, text):
    path.write_text(text, encoding="utf-8", newline="\n")


def rows(typ, name, encodings):
    return f"def {name} : List {typ} := [\n  " + ",\n  ".join(encodings) + "\n]\n"


def dec(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def energy_witnesses(circles):
    """Propose ample outwards-rounded witnesses. Lean recomputes each bound."""
    with localcontext() as ctx:
        ctx.prec = 70
        lower = []
        for i, (x, y, r, w) in enumerate(circles):
            total = Decimal(0)
            for j, (u, v, s, q) in enumerate(circles[:i + 1]):
                d_same = max((x-u)**2 + (y-v)**2, r*r, s*s)
                d_opp = max((x-u)**2 + (y+v)**2, r*r, s*s)
                factor = w*q / (4 if i == j else 2)
                total += dec(factor) * (dec(d_same).ln() + dec(d_opp).ln())
            lower.append(int((total*UNIT).to_integral_value(rounding=ROUND_FLOOR)) - 100_000)
        return lower


def constant_witness(energy):
    with localcontext() as ctx:
        ctx.prec = 70
        rho = Decimal(70)/46
        c = rho*(3-2*(2*rho).ln()) - rho*Decimal(energy)/UNIT
        zeros = ((0,10),(-1,10),(-2,10),(-3,11),(-4,12))
        poles = ((0,4),(2,1),(3,1),(4,1),(5,1),(6,1),(7,1))
        lengths = [(b-a,2) for a,b in zeros] + [(46-2*d,-m) for d,m in poles]
        for length, weight in lengths:
            l = Decimal(length)/46
            c -= weight*l*(l.ln()-1)
        return int((c*UNIT).to_integral_value(rounding=ROUND_FLOOR)) + 100_000


def data_module(doc, lowers, cap):
    analytic = doc["analytic"]
    panels = analytic["panels"]
    target = Fraction(doc["budgets"]["A"])*UNIT
    if target.denominator != 1:
        raise ValueError("analytic budget is not integral at the Lean precision")
    lower_list = ", ".join(map(str, lowers))
    return (
        "import OddZetaFour.G46.Certificate.Analytic\n\n"
        f"namespace {NAMESPACE}\n\n"
        + rows("Point", "knots", map(row, analytic["knots"]))
        + "\n"
        + rows("Circle", "circles", map(row, analytic["circles"]))
        + "\n"
        + rows("Panel", "panels", map(row, panels))
        + "\n"
        + f"def energyLowers : List Int := [{lower_list}]\n"
        + f"def constantCap : Int := {cap}\n"
        + f"def analyticCap : Int := {target.numerator}\n"
        + "def scalarCap : Int := analyticCap - constantCap\n"
        + f"def tailCap : Int := {int(Fraction(doc['budgets']['tail_derivative'])*UNIT)}\n\n"
        + f"end {NAMESPACE}\n"
    )


def module_header():
    return f"import {IMPORT}.Data\n\nnamespace {NAMESPACE}\n\n"


def pilot_modules(count, n_panels, n_circles):
    top = min(count, n_panels)
    first = "panels.take " + str(top)
    i = n_circles-1
    energy = f"checkEnergyRow circles {i} (energyLowers[{i}]!)"
    panel = f"checkPanels knots circles scalarCap ({first})"
    put(PILOTS/"PanelPilot.lean",
        module_header()
        + "set_option maxHeartbeats 0 in\n"
        + f"theorem pilotPanels : {panel} = true := by\n  decide +kernel\n\n"
        + "#print axioms pilotPanels\n\n"
        + f"end {NAMESPACE}\n")
    put(OUT/"EnergyPilot.lean",
        module_header()
        + f"theorem pilotConstant : checkConstant energyLowers.sum constantCap = true := by decide +kernel\n"
        + f"theorem pilotTail : checkTail knots circles tailCap = true := by decide +kernel\n"
        + "set_option maxHeartbeats 0 in\n"
        + f"theorem pilotEnergy : {energy} = true := by\n  decide +kernel\n\n"
        + "#print axioms pilotConstant\n"
        + "#print axioms pilotTail\n#print axioms pilotEnergy\n\n"
        + f"end {NAMESPACE}\n")
    put(PILOTS/"PilotEval.lean",
        module_header()
        + f"#eval {energy}\n"
        + f"#eval {panel}\n"
        + f"#eval (checkTail knots circles tailCap)\n"
        + f"#eval (checkGeometry knots circles)\n"
        + f"end {NAMESPACE}\n")


def generate_shards(kind, size, count, declaration, test):
    modules = []
    for j, start in enumerate(range(0, count, size)):
        name = f"{kind}{j:03d}"
        value = name[0].lower() + name[1:]
        length = min(size, count-start)
        put(OUT/f"{name}.lean",
            module_header()
            + declaration(value, start, length) + "\n\n"
            + "set_option maxHeartbeats 0 in\n"
            + f"theorem {value}Checked : {test(value, start)} = true := by\n  decide +kernel\n\n"
            + f"end {NAMESPACE}\n")
        modules.append((name, value))
    return modules


def aggregate(panel_chunks, energy_chunks):
    def join(chunks):
        return " ++ ".join(value for _, value in chunks)

    def proofs(chunks):
        return ", ".join(value+"Checked" for _, value in chunks)

    return (
        "".join(f"import {IMPORT}.{name}\n" for name, _ in panel_chunks+energy_chunks)
        + f"\nnamespace {NAMESPACE}\n\n"
        + "theorem geometryChecked : checkGeometry knots circles = true := by decide +kernel\n"
        + "theorem constantChecked : checkConstant energyLowers.sum constantCap = true := by decide +kernel\n"
        + "theorem tailChecked : checkTail knots circles tailCap = true := by decide +kernel\n"
        + "theorem panelPartitionChecked : checkPanelPartition knots panels = true := by decide +kernel\n\n"
        + f"private theorem panelCover : panels = {join(panel_chunks)} := by rfl\n"
        + f"private theorem energyCover : energyLowers = {join(energy_chunks)} := by rfl\n\n"
        + "theorem allPanelsChecked : checkPanels knots circles scalarCap panels = true := by\n"
        + "  rw [panelCover]\n"
        + f"  simp only [checkPanels_append, {proofs(panel_chunks)}, Bool.true_and]\n\n"
        + "theorem allEnergyChecked : checkEnergyRows circles 0 energyLowers = true := by\n"
        + "  rw [energyCover]\n"
        + f"  simp only [checkEnergyRows_append, {proofs(energy_chunks)}, Bool.true_and]\n\n"
        + f"end {NAMESPACE}\n"
    )


def split_pilot(doc, width):
    spec = importlib.util.spec_from_file_location("g46_verifier", ROOT/"verify-certificate-g46.py")
    numeric = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(numeric)
    raw = doc["analytic"]
    model = numeric.Analytic(raw)
    all_circles, es, es_i = model.two, model.es, model.es_i
    model.constant = numeric.ZERO
    edge, left, right = raw["panels"][0]
    u = model.xy(edge, Fraction(left))
    v = model.xy(edge, Fraction(right))

    def proposal(a, b, phase=False):
        model.peak.cache_clear()
        model.two = [] if phase else all_circles[2*a:2*b]
        model.es, model.es_i = (es, es_i) if phase else ([], [])

        def upper(p):
            result = model.peak(p)
            if not phase:
                result = result + numeric.TWO*numeric.PI*numeric.num(p[1])
            return numeric.ceildiv(result.hi*UNIT,numeric.Q) + 100_000

        lower = model.lower_second(u,v)*UNIT//numeric.Q - 100_000
        return f"⟨{upper(u)}, {upper(v)}, {lower}⟩"

    declarations = ["def firstPanel := panels[0]!",
                    f"def phaseProposal : PanelBound := {proposal(0,0,phase=True)}"]
    chunks = []
    for j, a in enumerate(range(0,len(raw["circles"]),width)):
        b = min(a+width,len(raw["circles"]))
        suffix = f"{j:03d}"
        chunks.append(suffix)
        declarations += [f"def circlePart{suffix} := (circles.drop {a}).take {b-a}",
                         f"def circleProposal{suffix} : PanelBound := {proposal(a,b)}"]
    put(OUT/"FirstPanelClaims.lean", module_header() + "\n".join(declarations) +
        f"\n\nend {NAMESPACE}\n")
    head = f"import {IMPORT}.FirstPanelClaims\n\nnamespace {NAMESPACE}\n\n"
    put(OUT/"FirstPanelPhase.lean", head + "set_option maxHeartbeats 0 in\n" +
        "theorem firstPanelPhase : checkPhasePanel knots firstPanel phaseProposal = true := by\n" +
        f"  decide +kernel\n\n#print axioms firstPanelPhase\n\nend {NAMESPACE}\n")
    for suffix in chunks:
        statement = f"checkCirclePanel knots firstPanel circlePart{suffix} circleProposal{suffix} = true"
        name = f"firstPanelCircle{suffix}"
        put(OUT/f"FirstPanelCircle{suffix}.lean", head + "set_option maxHeartbeats 0 in\n" +
            f"theorem {name} : {statement} := by\n  decide +kernel\n\n" +
            f"#print axioms {name}\n\nend {NAMESPACE}\n")
    circle_rows = ", ".join(f"(circlePart{i}, circleProposal{i})" for i in chunks)
    circle_checks = ", ".join(f"firstPanelCircle{i}" for i in chunks)
    imports = f"import {IMPORT}.FirstPanelPhase\n"
    imports += "".join(f"import {IMPORT}.FirstPanelCircle{i}\n" for i in chunks)
    put(OUT/"FirstPanelComplete.lean", imports + f"\nnamespace {NAMESPACE}\n\n" +
        f"def firstPanelCircleRows : List (List Circle × PanelBound) := [{circle_rows}]\n\n" +
        "theorem firstPanelComplete :\n" +
        "    firstPanelCircleRows.flatMap Prod.fst = circles ∧\n" +
        "    checkPhasePanel knots firstPanel phaseProposal = true ∧\n" +
        "    firstPanelCircleRows.all (fun (cs,b) => checkCirclePanel knots firstPanel cs b) = true ∧\n" +
        "    checkedChord scalarCap phaseProposal (firstPanelCircleRows.map Prod.snd) = true := by\n" +
        "  refine ⟨rfl, firstPanelPhase, ?_, ?_⟩\n" +
        f"  · simp only [firstPanelCircleRows, List.all_cons, List.all_nil, {circle_checks}, Bool.true_and]\n" +
        "  · decide +kernel\n\n" +
        f"#print axioms firstPanelComplete\n\nend {NAMESPACE}\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=ROOT/"g46/certificate.json")
    parser.add_argument("--pilot-size", type=int, default=1)
    parser.add_argument("--all", action="store_true", help="generate all certificate shard modules")
    parser.add_argument("--panel-shard-size", type=int, default=8)
    parser.add_argument("--energy-shard-size", type=int, default=4)
    parser.add_argument("--split-pilot", type=int, metavar="CIRCLES",
                        help="generate a complete first-panel pilot with circle subrows of this size")
    args = parser.parse_args()
    if min(args.pilot_size, args.panel_shard_size, args.energy_shard_size) < 1:
        parser.error("pilot and shard sizes must be positive")
    if args.split_pilot is not None and args.split_pilot < 1:
        parser.error("split pilot size must be positive")
    doc = json.loads(args.certificate.read_text(encoding="utf-8"))
    analytic = doc["analytic"]
    if doc["format"] != "g46-certificate-2" or analytic["energy_panels"] != 1:
        raise ValueError("expected the frozen Jensen certificate")
    circles = [tuple(map(Fraction, c)) for c in analytic["circles"]]
    lowers = energy_witnesses(circles)
    cap = constant_witness(sum(lowers))
    OUT.mkdir(parents=True, exist_ok=True)
    PILOTS.mkdir(parents=True, exist_ok=True)
    put(OUT/"Data.lean", data_module(doc, lowers, cap))
    pilot_modules(args.pilot_size, len(analytic["panels"]), len(circles))
    if args.split_pilot is not None:
        split_pilot(doc, args.split_pilot)
    if args.all:
        panel_chunks = generate_shards(
            "Panels", args.panel_shard_size, len(analytic["panels"]),
            lambda name, start, length: f"def {name} := (panels.drop {start}).take {length}",
            lambda name, _: f"checkPanels knots circles scalarCap {name}")
        energy_chunks = generate_shards(
            "Energy", args.energy_shard_size, len(circles),
            lambda name, start, length: f"def {name} := (energyLowers.drop {start}).take {length}",
            lambda name, start: f"checkEnergyRows circles {start} {name}")
        put(OUT/"All.lean", aggregate(panel_chunks, energy_chunks))


if __name__ == "__main__":
    main()


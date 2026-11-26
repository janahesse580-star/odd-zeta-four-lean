"""Generate deterministic Stage 1B geometry pilots or the complete indexed shards."""

import argparse
from fractions import Fraction as F
import importlib.util
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
MODULE = "OddZetaFour.G46.Certificate.Analytic.Stage1B"
NS = "OddZetaFour.G46.Certificate.Analytic.Stage1B"
OUT = ROOT / MODULE.replace(".", "/")
FULL_MODULE = f"{MODULE}.Full"
FULL_OUT = OUT / "Full"
PILOTS = ROOT / "g46/pilots"
FIX = 10**20
CURVE = 46*4096*10**9
CIRCLE = 10**9
MASS = 9999999998
CAP = F("-6.110891966")
ENDPOINT_CUSHION = F("0.00000000005")
PACKED_SHARD_START = 4


def load_reference(path):
    spec = importlib.util.spec_from_file_location("g46_reference", path)
    ref = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ref)
    return ref


def scaled(value, scale):
    x = F(value)*scale
    if x.denominator != 1:
        raise ValueError(f"coordinate {value} does not fit scale {scale}")
    return x.numerator


def ceil(value):
    return -((-value.numerator)//value.denominator)


def enclosure(ref, x):
    low = (x.lo*FIX)//ref.Q-100_000
    high = ceil(F(x.hi*FIX,ref.Q))+100_000
    return f"⟨{low}, {high}⟩"


def tree(nodes):
    if len(nodes) == 1:
        return ".leaf " + nodes[0]
    return ".node (" + tree(nodes[::2]) + ") (" + tree(nodes[1::2]) + ")"


def lean_row(values):
    return "⟨" + ", ".join(map(str,values)) + "⟩"


def put(path, text):
    data = text.encode("utf-8")
    if path.is_file() and path.read_bytes() == data:
        return
    path.write_bytes(data)


def emit_data(ref, data, indices):
    model = ref.Analytic(data)
    constantCap = ceil(F(model.constant.hi*FIX,ref.Q)) + 10**9
    model.constant = ref.ZERO
    log_nodes = [enclosure(ref, ref.ln(ref.num(F(i,64)))) for i in range(64,128)]
    atan_nodes = [enclosure(ref, ref.atan(ref.num(F(i,64)))) for i in range(64)]
    trans = [
        f"  ({tree(log_nodes)})",
        f"  ({tree(atan_nodes)})",
        f"  {enclosure(ref,ref.ln(ref.num(2)))}",
        f"  {enclosure(ref,ref.PI)}",
    ]
    circles = [lean_row([*(scaled(q,CIRCLE) for q in row[:3]), scaled(row[3],MASS)])
               for row in data["circles"]]
    knots = [lean_row(scaled(q,CURVE) for q in row) for row in data["knots"]]
    code = [
        "import OddZetaFour.G46.Certificate.Analytic.FastGeometry",
        "",
        f"namespace {NS}",
        "",
        f"def trans : FastTrans := .mk\n" + "\n".join(trans),
        "",
        "def circles : List FastCircle := [\n  " + ",\n  ".join(circles) + "\n]",
        "def knots : List IntPoint := [" + ", ".join(knots) + "]",
        f"def analyticCap : Int := {scaled(CAP,FIX)}",
        f"def constantCap : Int := {constantCap}",
        "def scalarCap : Int := analyticCap-constantCap",
    ]
    endpoints = {}
    panels = []
    for i in indices:
        edge, a, b = data["panels"][i]
        p0 = model.xy(edge,F(a))
        p1 = model.xy(edge,F(b))
        for p in (p0,p1):
            if p not in endpoints:
                idx = len(endpoints)
                cap = ceil((F(model.peak(p).hi,ref.Q)+ENDPOINT_CUSHION)*FIX)
                endpoints[p] = (idx, cap)
                code += [f"def point{idx} : IntPoint := {lean_row(scaled(x,CURVE) for x in p)}",
                         f"def upper{idx} : Int := {cap}"]
        lower = model.lower_second(p0,p1)*FIX//ref.Q-10**10
        panels.append((i,endpoints[p0][0],endpoints[p1][0],edge,F(a),F(b)))
        code += [f"def lower{i} : Int := {lower}"]
    code += ["",f"end {NS}",""]
    put(OUT/"Data.lean","\n".join(code))
    return endpoints,panels


def emit_pilots(endpoints,panels):
    def file(name,theorems):
        code = [f"import {MODULE}.Data","",f"open {NS}","open OddZetaFour.G46.Certificate.Analytic",""]
        for thm,expr in theorems:
            code += ["set_option maxHeartbeats 0 in",
                     f"theorem {thm} : {expr} = true := by decide +kernel",
                     f"#print axioms {thm}",""]
        put(PILOTS/f"{name}.lean","\n".join(code))

    endpoint_theorems = []
    for idx,_ in endpoints.values():
        thm = (f"endpoint{idx}Checked",f"checkEndpointUpper trans circles point{idx} upper{idx}")
        endpoint_theorems.append(thm)
        file(f"FastEndpoint{idx}",[
            thm])
    curvature_theorems = []
    binding_theorems = []
    for i,a,b,edge,left,right in panels:
        tests = [
            (f"curvature{i}Checked",f"checkSecond circles point{a} point{b} lower{i}"),
            (f"chord{i}Checked",f"checkBoundedPanel upper{a} upper{b} lower{i} scalarCap")]
        bindings = [
            (f"left{i}Bound",f"checkDyadicPoint point{a} knots[{edge}]! knots[{edge+1}]! "
                f"{left.numerator} {left.denominator}"),
            (f"right{i}Bound",f"checkDyadicPoint point{b} knots[{edge}]! knots[{edge+1}]! "
                f"{right.numerator} {right.denominator}")]
        curvature_theorems.extend(tests)
        binding_theorems.extend(bindings)
        file(f"FastPanel{i}",tests+bindings)
    file("FastTransPilot",[("tableChecked","FastTrans.check trans")])
    file("FastEndpointBatch",endpoint_theorems)
    file("FastPanelBatch",curvature_theorems)
    file("FastGeometryImport",[])
    file("FastBindingPilot",[
        ("knotsBound","checkIntegerKnots OddZetaFour.G46.Certificate.Analytic.Generated.knots knots"),
        ("circlesBound","checkIntegerCircles OddZetaFour.G46.Certificate.Analytic.Generated.circles circles"),
        *binding_theorems])
    binding_file = PILOTS/"FastBindingPilot.lean"
    put(binding_file,"import OddZetaFour.G46.Certificate.Analytic.Generated.Data\n"+
        binding_file.read_text(encoding="utf-8"))

    evals = [f"#eval (fastEndpoint trans circles point{i}, upper{i})" for i,_ in endpoints.values()]
    evals += [f"#eval (fastSecond circles point{a} point{b}, lower{i}, "
              f"checkBoundedPanel upper{a} upper{b} lower{i} scalarCap)" for i,a,b,*_ in panels]
    put(PILOTS/"FastGeometryEval.lean",f"import {MODULE}.Data\nopen {NS}\n"
        "open OddZetaFour.G46.Certificate.Analytic\n" + "\n".join(evals) + "\n")


def full_rows(ref, data):
    model = ref.Analytic(data)
    model.constant = ref.ZERO
    endpoints = {}
    panels = []
    for i, (edge, left, right) in enumerate(data["panels"]):
        left, right = F(left), F(right)
        p = model.xy(edge,left)
        q = model.xy(edge,right)
        for point in (p,q):
            if point not in endpoints:
                upper = ceil((F(model.peak(point).hi,ref.Q)+ENDPOINT_CUSHION)*FIX)
                endpoints[point] = (len(endpoints),upper)
        a = endpoints[p][0]
        b = endpoints[q][0]
        if (a,b) != (i,i+1):
            raise ValueError(f"panel {i} does not use adjacent path indexes")
        lower = model.lower_second(p,q)*FIX//ref.Q-10**10
        panels.append(lean_row((edge,a,b,left.numerator,left.denominator,
                                right.numerator,right.denominator,lower)))
    if len(endpoints) != 189:
        raise ValueError("expected 189 distinct contour endpoints")
    endpoint_rows = [
        lean_row((lean_row(scaled(q,CURVE) for q in point),upper))
        for point, (_,upper) in endpoints.items()
    ]
    return endpoint_rows,panels


def lean_list(name, typ, rows):
    return f"def {name} : List {typ} := [\n  " + ",\n  ".join(rows) + "\n]\n"


def full_header(imports):
    return ("".join(f"import {name}\n" for name in imports)
            + f"\nnamespace {FULL_MODULE}\n\n"
            + "open OddZetaFour.G46.Certificate.Analytic\n\n")


def full_footer():
    return f"\nend {FULL_MODULE}\n"


def full_shard_source(kind, rows_name, row_type, index, start, rows, check):
    filename = f"{kind}{index:03d}"
    name = filename[0].lower()+filename[1:]
    header = full_header([f"{FULL_MODULE}.Data"])
    if index < PACKED_SHARD_START:
        body = (header
                + f"def {name} := ({rows_name}.drop {start}).take {len(rows)}\n\n"
                + "set_option maxHeartbeats 0 in\n"
                + "set_option maxRecDepth 10000 in\n"
                + f"theorem {name}Checked : {name}.all ({check}) = true := by decide +kernel\n"
                + full_footer())
        return filename,name,body

    aliases = []
    lines = [header + "set_option maxHeartbeats 0\nset_option maxRecDepth 10000\n\n"]
    for i,row in enumerate(rows,start):
        alias = f"{name}Row{i:03d}"
        aliases.append(alias)
        lines += [f"private def {alias} : {row_type} := {row}\n",
                  f"private theorem {alias}Checked : ({check}) {alias} = true := by decide +kernel\n\n"]
    proofs = ", ".join(alias+"Checked" for alias in aliases)
    lines += [f"def {name} : List {row_type} := ["+", ".join(aliases)+"]\n\n",
              f"theorem {name}Checked : {name}.all ({check}) = true := by\n",
              f"  simp only [{name}, List.all_cons, List.all_nil, {proofs}, Bool.true_and]\n",
              full_footer()]
    return filename,name,"".join(lines)


def emit_full_shards(kind, rows_name, row_type, rows, width, check):
    result = []
    for j,start in enumerate(range(0,len(rows),width)):
        filename,name,body = full_shard_source(kind,rows_name,row_type,j,start,rows[start:start+width],check)
        put(FULL_OUT/f"{filename}.lean",body)
        result.append((filename,name))
    return result


def emit_full(ref, data):
    endpoints, panels = full_rows(ref,data)
    FULL_OUT.mkdir(parents=True,exist_ok=True)
    data_imports = [f"{MODULE}.Data","OddZetaFour.G46.Certificate.Analytic.IndexedGeometry"]
    put(FULL_OUT/"Data.lean",full_header(data_imports)
        + lean_list("endpointRows","EndpointRow",endpoints) + "\n"
        + lean_list("panelRows","IndexedPanel",panels)
        + full_footer())

    endpoint_check = "checkEndpointRow trans circles"
    panel_check = "checkIndexedPanel knots endpointRows circles scalarCap"
    ep_shards = emit_full_shards("Endpoints","endpointRows","EndpointRow",endpoints,16,endpoint_check)
    pn_shards = emit_full_shards("Panels","panelRows","IndexedPanel",panels,16,panel_check)
    put(FULL_OUT/"Setup.lean",full_header([f"{FULL_MODULE}.Data",
            "OddZetaFour.G46.Certificate.Analytic.Generated.Data"])
        + "set_option maxHeartbeats 0\nset_option maxRecDepth 10000\n\n"
        + "theorem tableChecked : FastTrans.check trans = true := by decide +kernel\n"
        + "theorem knotsBound :\n"
        + "    checkIntegerKnots OddZetaFour.G46.Certificate.Analytic.Generated.knots knots = true := by\n"
        + "  decide +kernel\n"
        + "theorem circlesBound :\n"
        + "    checkIntegerCircles OddZetaFour.G46.Certificate.Analytic.Generated.circles circles = true := by\n"
        + "  decide +kernel\n"
        + "theorem coverageChecked : checkIndexedCoverage knots endpointRows panelRows = true := by\n"
        + "  decide +kernel\n" + full_footer())

    def cover(rows,shards):
        return f"private theorem {rows}Cover : {rows} = " + " ++ ".join(name for _,name in shards) + " := by rfl\n"

    def joined(theorem,rows,shards,check):
        lemmas = ", ".join(name+"Checked" for _,name in shards)
        return (f"theorem {theorem} : {rows}.all ({check}) = true := by\n"
                + f"  rewrite [{rows}Cover]\n"
                + f"  simp only [List.all_append, {lemmas}, Bool.true_and]\n")

    put(FULL_OUT/"All.lean",full_header([f"{FULL_MODULE}.Setup"]
            + [f"{FULL_MODULE}.{name}" for name,_ in ep_shards+pn_shards])
        + "set_option maxHeartbeats 0\nset_option maxRecDepth 10000\n\n"
        + cover("endpointRows",ep_shards) + cover("panelRows",pn_shards) + "\n"
        + joined("allEndpointsChecked","endpointRows",ep_shards,endpoint_check) + "\n"
        + joined("allPanelsChecked","panelRows",pn_shards,panel_check) + "\n"
        + "theorem endpointCheckedAt (i : Nat) (row : EndpointRow)\n"
        + "    (h : endpointRows[i]? = some row) : checkEndpointRow trans circles row = true :=\n"
        + "  List.all_eq_true.mp allEndpointsChecked row (List.mem_of_getElem? h)\n\n"
        + "theorem panelCheckedAt (i : Nat) (row : IndexedPanel)\n"
        + "    (h : panelRows[i]? = some row) :\n"
        + "    checkIndexedPanel knots endpointRows circles scalarCap row = true :=\n"
        + "  List.all_eq_true.mp allPanelsChecked row (List.mem_of_getElem? h)\n\n"
        + "theorem geometryChecked : IndexedGeometryChecked trans knots endpointRows circles panelRows scalarCap :=\n"
        + "  ⟨tableChecked, allEndpointsChecked, allPanelsChecked, coverageChecked⟩\n"
        + full_footer())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=ROOT/"g46/certificate.json")
    parser.add_argument("--proposal", type=Path, help="override the certificate with flat Stage 1B analytic data")
    parser.add_argument("--reference", type=Path, default=ROOT/"verify-certificate-g46.py")
    parser.add_argument("--panel", type=int, nargs="+", default=[0,22,51,80,105,129,152,187])
    parser.add_argument("--all", action="store_true", help="generate all endpoint and panel shards")
    args = parser.parse_args()
    doc = json.loads((args.proposal or args.certificate).read_text(encoding="utf-8"))
    data = doc.get("analytic", doc)
    if len(data["panels"]) != 188 or data["energy_panels"] != 1:
        raise ValueError("expected the Stage 1B 188-panel Jensen proposal")
    if len(args.panel) > 8 or any(not 0<=i<188 for i in args.panel):
        parser.error("choose one to eight representative panel indexes")
    ref = load_reference(args.reference)
    OUT.mkdir(parents=True,exist_ok=True)
    PILOTS.mkdir(parents=True,exist_ok=True)
    emit_pilots(*emit_data(ref,data,list(dict.fromkeys(args.panel))))
    if args.all:
        emit_full(ref,data)


if __name__ == "__main__":
    main()

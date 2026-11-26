#!/usr/bin/env python3
"""Generate exact arithmetic summaries by composing the frozen G46 shards."""

from argparse import ArgumentParser
from fractions import Fraction
import json
from pathlib import Path

CERT = "OddZetaFour.G46.Certificate"
SHARD_SIZE = 32
GROUP_SIZE = 16
HEADER = "/- Generated from the frozen G46 certificate by g46/generate_arithmetic_aggregate.py. -/\n"


def point(value):
    r = Fraction(value)
    return f"⟨{r.numerator}, {r.denominator}⟩"


def rat(value):
    r = Fraction(value)
    return f"upperRat ({r.numerator}) {r.denominator}"


def partition(rows, start, finish):
    previous = Fraction(start)
    for index, row in enumerate(rows):
        a, b = Fraction(row["a"]), Fraction(row["b"])
        if a != previous or b <= a:
            raise ValueError(f"invalid interval at row {index}: {a}..{b}")
        previous = b
    if previous != Fraction(finish):
        raise ValueError(f"last endpoint {previous} differs from {finish}")


def emit(output, stem, imports, content):
    lines = [HEADER.rstrip("\n")]
    lines.extend(f"import {CERT}.{path}" for path in imports)
    lines.extend(["", f"namespace {CERT}", "", "set_option maxHeartbeats 0",
                  "set_option maxRecDepth 50000", "", content,
                  f"end {CERT}", ""])
    (output / f"{stem}.lean").write_text("\n".join(lines), encoding="utf-8", newline="\n")


def chunks(rows, width):
    return [rows[i:i + width] for i in range(0, len(rows), width)]


def arithmetic_keys(kind):
    if kind == "small":
        return ("SmallRow", "SmallRow.a", "SmallRow.b", "smallUnits", "smallUnits_append")
    return ("MiddleRow", "middleLeft", "middleRight", "upperSum middleUpper", "upperSum_append")


def checker(kind, name):
    if kind == "small":
        return f"{name}.all checkSmallRow"
    return f"checkFastMiddle {name}"


def compose_chain(parts):
    proof = parts[-1] + "_chain"
    for name in reversed(parts[:-1]):
        proof = f"checkBandChain_append {name}_chain ({proof})"
    return proof


def simp_rules(rules):
    lines = [", ".join(rules[i:i + 6]) for i in range(0, len(rules), 6)]
    return ",\n    ".join(lines)


def summary(kind, name, parts, a, b, bound):
    typ, left, right, total, append = arithmetic_keys(kind)
    flatten = [name, "List.flatten_cons", "List.flatten_nil", "List.append_nil"]
    list_parts = "[" + ", ".join(parts) + "].flatten"
    check_append = "List.all_append" if kind == "small" else "checkFastMiddle_append"
    binary = len(parts) > 1
    check_rules = flatten + ([check_append] if binary else []) + [f"{p}_checked" for p in parts]
    if binary:
        check_rules.append("Bool.and_true")
    chain_rules = simp_rules(flatten)
    sum_rules = flatten + ([append] if binary else []) + [f"{p}_upper" for p in parts]
    numeral = str(bound) if kind == "small" else rat(bound)
    return (
        f"def {name} : List {typ} := {list_parts}\n\n"
        f"theorem {name}_checked : {checker(kind, name)} = true := by\n"
        f"  simp only [{simp_rules(check_rules)}]\n\n"
        f"theorem {name}_chain :\n"
        f"    checkBandChain {left} {right} {point(b)} {point(a)} {name} = true := by\n"
        f"  simpa only [{chain_rules}] using\n"
        f"    ({compose_chain(parts)})\n\n"
        f"theorem {name}_upper : {total} {name} = {numeral} := by\n"
        f"  simp only [{simp_rules(sum_rules)}] <;> decide +kernel\n\n"
    )


def generate_groups(output, kind, rows):
    _, left, right, total, _ = arithmetic_keys(kind)
    result = []
    pieces = chunks(rows, SHARD_SIZE)
    for i, group in enumerate(chunks(pieces, GROUP_SIZE)):
        module = f"Arithmetic{kind.capitalize()}{i:03d}"
        label = f"{kind}Group{i:03d}"
        imports = ["ArithmeticSummary"]
        names = []
        bound = 0
        source = []
        for j, shard in enumerate(group, i * GROUP_SIZE):
            name = f"{kind}{j:03d}"
            names.append(name)
            imports.append(f"Generated.{kind.capitalize()}{j:03d}")
            a, b = shard[0]["a"], shard[-1]["b"]
            if kind == "small":
                units = sum(r["upper_units"] for r in shard)
                shard_bound = str(units)
                bound += units
            else:
                value = sum(Fraction(r["upper"]) for r in shard)
                shard_bound = rat(value)
                bound += value
            source.extend([
                f"private theorem {name}_chain :\n"
                f"    checkBandChain {left} {right} {point(b)} {point(a)} {name} = true := by\n"
                f"  decide +kernel\n\n",
                f"private theorem {name}_upper : {total} {name} = {shard_bound} := by\n"
                f"  decide +kernel\n\n",
            ])
        start, finish = group[0][0]["a"], group[-1][-1]["b"]
        source.append(summary(kind, label, names, start, finish, bound))
        emit(output, module, imports, "".join(source))
        result.append((module, label, bound))
    return result


def generate_tail(output, low, high, sites, tail):
    lo_val, hi_val, site_val, tail_val = (
        sum(Fraction(r["upper"]) for r in rows) for rows in (low, high, sites, tail)
    )
    if [row["k"] for row in tail] != [1, 2, 3]:
        raise ValueError("factorial tail must contain the frozen layers 1, 2, 3")
    if any(Fraction(row["a"]) != 46 or Fraction(row["b"]) != Fraction(140, row["k"])
           for row in tail):
        raise ValueError("a frozen factorial layer has an unexpected interval")
    data = [
        ("shortBelow31", "ShortRow.a ShortRow.b", 25, 31, "shortUpper", lo_val),
        ("shortAbove31", "ShortRow.a ShortRow.b", 31, 46, "shortUpper", hi_val),
        ("highRows", "HighRow.a HighRow.b", 46, 54, "highUpper", site_val),
    ]
    n = len(low)
    source = [
        f"def shortBelow31 : List ShortRow := shortRows.take {n}\n\n",
        f"def shortAbove31 : List ShortRow := shortRows.drop {n}\n\n",
    ]
    for name, fields, a, b, upper, value in data:
        source.extend([
            f"theorem {name}_chain :\n"
            f"    checkBandChain {fields} {point(b)} {point(a)} {name} = true := by\n"
            f"  decide +kernel\n\n",
            f"theorem {name}_upper : upperSum {upper} {name} = {rat(value)} := by\n"
            f"  decide +kernel\n\n",
        ])
    source.extend([
        "theorem factorialTail_layers : factorialTailRows.map FactorialTailRow.k = [1, 2, 3] := by\n"
        "  decide +kernel\n\n",
        "theorem factorialTail_intervals :\n"
        "    factorialTailRows.map (fun r => (upperRat 46 1, upperRat 140 r.k)) =\n"
        "      [(upperRat 46 1, upperRat 140 1), (upperRat 46 1, upperRat 70 1),\n"
        "       (upperRat 46 1, upperRat 140 3)] := by\n"
        "  decide +kernel\n\n",
        f"theorem factorialTailRows_upper : upperSum factorialUpper factorialTailRows = {rat(tail_val)} := by\n"
        "  decide +kernel\n\n",
    ])
    imports = ["ArithmeticSummary", "Generated.ShortWindow", "Generated.HighTail"]
    emit(output, "ArithmeticTail", imports, "".join(source))
    return [lo_val, hi_val, site_val, tail_val]


def generate_total(output, sg, mg, remaining, expected):
    small_total = sum(val for _, _, val in sg)
    middle_total = sum(val for _, _, val in mg)
    check = Fraction(small_total, 10**18) + middle_total + sum(remaining)
    if check != expected:
        raise ValueError("row sums do not equal the frozen total C")
    if check > Fraction(6050, 1000):
        raise ValueError("frozen total C exceeds the Stage 1B arithmetic threshold")
    imports = [f"Generated.{module}" for module, _, _ in sg + mg]
    imports.append("Generated.ArithmeticTail")
    source = [
        summary("small", "smallBandRows", [name for _, name, _ in sg], 0, 1, small_total),
        summary("middle", "middleBandRows", [name for _, name, _ in mg],
                "11/20", 25, middle_total),
        "theorem arithmeticRowsChecked :\n"
        "    smallBandRows.all checkSmallRow = true ∧ checkFastMiddle middleBandRows = true ∧\n"
        "    shortRows.all checkShortRow = true ∧ highRows.all checkHighRow = true ∧\n"
        "    factorialTailRows.all checkFactorialTail = true :=\n"
        "  ⟨smallBandRows_checked, middleBandRows_checked, shortWindow_checked,\n"
        "   highTail_checked.1, highTail_checked.2⟩\n\n",
        "theorem arithmeticBandsCovered :\n"
        "    checkBandChain SmallRow.a SmallRow.b ⟨1, 1⟩ ⟨0, 1⟩ smallBandRows = true ∧\n"
        "    checkBandChain middleLeft middleRight ⟨25, 1⟩ ⟨11, 20⟩ middleBandRows = true ∧\n"
        "    checkBandChain ShortRow.a ShortRow.b ⟨31, 1⟩ ⟨25, 1⟩ shortBelow31 = true ∧\n"
        "    checkBandChain ShortRow.a ShortRow.b ⟨46, 1⟩ ⟨31, 1⟩ shortAbove31 = true ∧\n"
        "    checkBandChain HighRow.a HighRow.b ⟨54, 1⟩ ⟨46, 1⟩ highRows = true ∧\n"
        "    factorialTailRows.map FactorialTailRow.k = [1, 2, 3] :=\n"
        "  ⟨smallBandRows_chain, middleBandRows_chain, shortBelow31_chain,\n"
        "   shortAbove31_chain, highRows_chain, factorialTail_layers⟩\n\n",
        "def arithmeticBudget : Rat :=\n"
        "  upperRat (smallUnits smallBandRows) (10^18) + upperSum middleUpper middleBandRows +\n"
        "    upperSum shortUpper shortBelow31 + upperSum shortUpper shortAbove31 +\n"
        "    upperSum highUpper highRows + upperSum factorialUpper factorialTailRows\n\n",
        f"theorem arithmeticBudget_exact : arithmeticBudget = {rat(expected)} := by\n"
        "  rw [arithmeticBudget, smallBandRows_upper, middleBandRows_upper,\n"
        "    shortBelow31_upper, shortAbove31_upper, highRows_upper, factorialTailRows_upper] <;> decide +kernel\n\n",
        "theorem arithmeticBudget_le : arithmeticBudget ≤ upperRat 6050 1000 := by\n"
        "  rw [arithmeticBudget_exact] <;> decide +kernel\n",
    ]
    emit(output, "ArithmeticTotal", imports, "".join(source))


def main():
    root = Path(__file__).resolve().parent.parent
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=root / "g46" / "certificate.json")
    parser.add_argument("--output", type=Path, default=root / "OddZetaFour" / "G46" /
                        "Certificate" / "Generated")
    args = parser.parse_args()
    data = json.loads(args.certificate.read_text(encoding="utf-8-sig"))
    ar = data["arithmetic"]
    small, middle = ar["small"], ar["middle"]
    low, high = ar["signed_25_31"], ar["signed_31_46"]["isolated"]
    sites, tail = ar["high_sites_isolated"], ar["high_factorial"]
    if (len(small), len(middle), len(low), len(high), len(sites), len(tail)) != (2124, 3869, 18, 25, 9, 3):
        raise ValueError("the arithmetic fixture does not match the frozen Stage 1B row counts")
    partition(small, 0, 1)
    partition(middle, "11/20", 25)
    partition(low, 25, 31)
    partition(high, 31, 46)
    partition(sites, 46, 54)
    args.output.mkdir(parents=True, exist_ok=True)
    small_groups = generate_groups(args.output, "small", small)
    middle_groups = generate_groups(args.output, "middle", middle)
    remaining = generate_tail(args.output, low, high, sites, tail)
    generate_total(args.output, small_groups, middle_groups, remaining, Fraction(data["budgets"]["C"]))


if __name__ == "__main__":
    main()





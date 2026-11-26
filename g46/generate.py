"""Generate immutable Lean checker inputs from the frozen G46 certificate."""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / 'OddZetaFour' / 'G46' / 'Certificate' / 'Generated'
SPACE = 'OddZetaFour.G46.Certificate'
HEADER = '/- Generated from g46/certificate.json by g46/generate.py. -/\n'
SHARD_SIZE = 32


def frac(value):
    f = Fraction(value)
    return f.numerator, f.denominator


def point(value):
    n, d = frac(value)
    return f'⟨{n}, {d}⟩'


def signed(n):
    return f'({n})' if n < 0 else str(n)


def rows_definition(name, typ, rows):
    return (f'def {name} : List {typ} := [\n  '
            + ',\n  '.join(rows) + '\n]\n\n')


def program(import_, source):
    return (HEADER + f'import {SPACE}.{import_}\n\n'
            + f'namespace {SPACE}\n\nset_option maxHeartbeats 0\n'
            + 'set_option maxRecDepth 50000\n\n' + source
            + f'end {SPACE}\n')


def hurwitz_witness(lower):
    a = Fraction(lower)
    d = a.denominator
    q = a.numerator+(2 if a < Fraction(9,11) else 1)*d
    unit = 10**26
    quot = lambda n, den: -(-n//den)
    terms = [(quot(unit*d*d,x*x),quot(unit*d**3,x**3))
             for x in (q+j*d for j in range(20))]
    last = q+19*d
    terms.append((quot(unit*d,last),quot(unit*d*d,2*last*last)))
    return '['+', '.join(f'({x}, {y})' for x,y in terms)+']'


def small_source(key, records):
    name = f'small{key}'
    units = sum(r['upper_units'] for r in records)
    rows = [f"⟨{point(r['a'])}, {point(r['b'])}, {r['upper_units']}, {hurwitz_witness(r['a'])}⟩" for r in records]
    return program('Arithmetic',rows_definition(name, 'SmallRow', rows) +
        f'theorem {name}_checked : {name}.all checkSmallRow = true := by\n'
        '  decide +kernel\n\n'
        f'theorem {name}_units : ({name}.foldl (fun s r => s + r.upperUnits) 0) = {units} := by\n'
        '  decide +kernel\n\n')


def short_source(records):
    rows = []
    for row in records:
        n, d = frac(row['upper'])
        rows.append(f"⟨{point(row['a'])}, {point(row['b'])}, {row['q']}, "
                    f"{signed(row['cutoff'])}, {signed(n)}, {d}⟩")
    return program('ShortWindow',rows_definition('shortRows', 'ShortRow', rows) +
        'theorem shortWindow_checked : shortRows.all checkShortRow = true := by\n'
        '  decide +kernel\n\n')


def high_source(sites, tails):
    rows = []
    for row in sites:
        n, d = frac(row['upper'])
        rows.append(f"⟨{point(row['a'])}, {point(row['b'])}, {n}, {d}⟩")
    tail_rows = []
    for row in tails:
        n, d = frac(row['upper'])
        tail_rows.append(f"⟨{row['k']}, {n}, {d}⟩")
    return program('Arithmetic',rows_definition('highRows', 'HighRow', rows)
        + rows_definition('factorialTailRows', 'FactorialTailRow', tail_rows)
        + 'theorem highTail_checked : highRows.all checkHighRow = true ∧\n'
          '    factorialTailRows.all checkFactorialTail = true := by\n'
          '  decide +kernel\n\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certificate',type=Path,default=ROOT/'g46'/'certificate.json')
    size=parser.add_mutually_exclusive_group()
    size.add_argument('--all',dest='all',action='store_true',help='generate all certificate shards (default)')
    size.add_argument('--pilot',dest='all',action='store_false',help='generate representative pilots only')
    parser.set_defaults(all=True)
    parser.add_argument('--only',choices=('arithmetic','middle','analytic','jensen','geometry'))
    args = parser.parse_args()
    ar = json.loads(args.certificate.read_text(encoding='utf-8'))['arithmetic']
    if args.only in (None,'arithmetic'):
        OUT.mkdir(parents=True,exist_ok=True)
        small = ar['small'] if args.all else ar['small'][:SHARD_SIZE]
        for i in range(0,len(small),SHARD_SIZE):
            key=f'{i//SHARD_SIZE:03d}'
            (OUT/f'Small{key}.lean').write_text(
                small_source(key,small[i:i+SHARD_SIZE]),encoding='utf-8',newline='\r\n')
        (OUT/'ShortWindow.lean').write_text(short_source(
            ar['signed_25_31']+ar['signed_31_46']['isolated']),encoding='utf-8',newline='\r\n')
        (OUT/'HighTail.lean').write_text(high_source(
            ar['high_sites_isolated'],ar['high_factorial']),encoding='utf-8',newline='\r\n')
    if args.all and args.only in (None,'arithmetic'):
        aggregate=Path(__file__).with_name('generate_arithmetic_aggregate.py')
        subprocess.run([sys.executable,str(aggregate),'--certificate',str(args.certificate)],check=True)
    for part in ('middle','analytic','jensen','geometry'):
        if args.only not in (None,part):
            continue
        script = Path(__file__).with_name(
            'generate_fast_geometry.py' if part == 'geometry' else f'generate_{part}.py')
        switches = ['--all'] if args.all and part != 'analytic' else []
        subprocess.run([sys.executable,str(script),'--certificate',str(args.certificate),
                        *switches],check=True)

if __name__=='__main__':
    main()


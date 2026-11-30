"""Expand two PARI ECPP transcripts into small Lean proof modules and replay them."""
import argparse
import os
from pathlib import Path
import runpy
import shutil
import subprocess


def operations(n, a):
    def add(P, Q, witnesses):
        if P is None:
            return Q
        if Q is None:
            return P
        x, y = P
        v, w = Q
        if x == v:
            if (y + w) % n == 0:
                return None
            if y != w:
                raise ValueError('Singular addition')
            d, t = 2 * y, 3 * x * x + a
        else:
            d, t = v - x, w - y
        inv = pow(d, -1, n)
        witnesses.append(inv)
        slope = t * inv % n
        u = (slope * slope - x - v) % n
        return u, (slope * (x - u) - y) % n

    def multiply(k, P, witnesses):
        value = None
        for bit in bin(k)[2:]:
            value = add(value, value, witnesses)
            if bit == '1':
                value = add(value, P, witnesses)
        return value
    return multiply


def emit(kind, rows, out):
    modules = []
    for i in reversed(range(len(rows))):
        n, trace, factor, a, coords = rows[i]
        q, r = divmod(n + 1 - trace, factor)
        if r or (i + 1 < len(rows) and q != rows[i + 1][0]):
            raise ValueError('The auxiliary prime differs from the next subject')
        x, y = coords
        a %= n
        b = (y*y - x*x*x - a*x) % n
        multiply = operations(n, a)
        P = multiply(factor, coords, [])
        invs = []
        if P is None or multiply(q, P, invs) is not None:
            raise ValueError('The proposed point does not have the required order')
        if 4*n >= (q-1)**2:
            raise ValueError('The elementary point-count bound is insufficient')
        disc_inv = pow(4*a*a*a + 27*b*b, -1, n)
        row_module = f'Curve{kind}Row{i:02d}'
        previous = modules[-1] if modules else 'CurveSmallPrimes'
        previous_theorem = f'OMA.CurveCounts.{previous}' if modules else f'OMA.CurveCounts.pr_{q}'
        chunks = [invs[j:j+48] for j in range(0, len(invs), 48)]
        text = [f'import {previous}', '', 'namespace OMA.CurveCounts',
                f'namespace {row_module}Data', 'set_option maxRecDepth 16000']
        for j, chunk in enumerate(chunks):
            text.append(f'private def w{j} : List ℕ := [' + ',\n'.join(map(str, chunk)) + ']')
        text.append('def inverses : List ℕ := '+ ' ++ '.join(f'w{j}' for j in range(len(chunks))))
        text.extend([f'end {row_module}Data', 'set_option maxRecDepth 48000 in',
                     'set_option maxHeartbeats 30000000 in',
                     f'theorem {row_module} : Nat.Prime {n} := by',
                     f'  apply Hex.ECPP.natPrime_of_large_step (a := {a}) (b := {b})',
                     f'    (x := {P[0]}) (y := {P[1]}) (discrInv := {disc_inv})',
                     f'    (inverses := {row_module}Data.inverses) {previous_theorem}',
                     '  · decide +kernel', '  · decide +kernel',
                     'end OMA.CurveCounts', f'#print axioms OMA.CurveCounts.{row_module}'])
        (out/(row_module+'.lean')).write_text('\n'.join(text)+'\n', encoding='utf-8')
        modules.append(row_module)
    return modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work', required=True, type=Path)
    parser.add_argument('--emit-only', action='store_true')
    args = parser.parse_args()
    package = Path(__file__).resolve().parent
    out = args.work.resolve()
    out.mkdir(parents=True, exist_ok=True)
    rows = runpy.run_path(str(package/'curve_rows.py'))['ROWS']
    setup = ['NightCurveArithmetic','NightCurveReduction','NightCurveSound','CurveSmallPrimes']
    chains = {e: emit(e, rows[e], out) for e in (811, 827)}
    modules = setup + chains[811] + chains[827] + ['NightCurveCounts']
    for mod in setup + ['NightCurveCounts']:
        source = package/(mod+'.lean')
        if source.exists() and source.parent != out:
            shutil.copyfile(source, out/source.name)
    if args.emit_only:
        return
    env = dict(os.environ, LEAN_PATH=str(out)+os.pathsep+os.environ.get('LEAN_PATH',''))
    for name in modules:
        subprocess.run(['lean','-j','1','-M','25500','-o',name+'.olean',name+'.lean'],cwd=out,env=env,check=True)


if __name__ == '__main__':
    main()

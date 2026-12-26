"""High-precision period checks from the exported physical matrices.

The four-mode checks concern the neutral tensor block of the sign-averaged
period, a limit of finite alternations. They do not optimize over signals.
The two-mode check uses the actual finite word in Section 3.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

import mpmath as mp
import sympy as sp

from continuous import load_original, recover_complex
from model import read_sparse, virtual_matrices

ROOT = Path(__file__).resolve().parents[1]


def as_mp(mat):
    def number(q):
        r, i = q.as_real_imag()
        return (mp.mpf(int(r.p)) / int(r.q)
                + mp.j * (mp.mpf(int(i.p)) / int(i.q)) if i
                else mp.mpf(int(r.p)) / int(r.q))
    out = mp.matrix(mat.rows, mat.cols)
    for (i, j), val in mat.todok().items():
        out[i,j] = number(val)
    return out


def fast_time(lam, eps):
    mat = as_mp(lam)
    for row in range(lam.rows//2):
        for col in range(lam.cols):
            mat[row,col] *= eps
    return mat


def impulsive(data):
    # Original coordinates y1,y2,w1,w2. The reset reads y2+w2.
    lam = read_sparse(data["Lambda"])
    dim = lam.rows//4
    _, _, J, H = virtual_matrices()
    injection = sp.zeros(2*dim,dim).col_join(sp.eye(dim)).col_join(sp.eye(dim))
    read = sp.zeros(dim,dim).row_join(sp.eye(dim))
    read = read.row_join(read)
    eps = mp.mpf(2)**-8
    count = 2**22
    s = 5 * mp.log(2)
    flow = mp.expm((s/count)*fast_time(lam,eps))
    T = as_mp(read) * flow * as_mp(injection)
    # The final mark is the rank-two projection and all earlier ones use label 0.
    witness = as_mp(H) * (T**count) * as_mp(J)
    roots = mp.eig(witness,left=False,right=False)
    rho = max(map(abs,roots))
    rate = mp.log(rho)/(eps*s)
    if not (rho>1 and rate>mp.mpf("0.06")):
        raise RuntimeError("the finite word failed its regression bound")
    return rho,rate


def averaged_matrices(data):
    # Average the original Lambda's before any changes of variables.
    indices = list(range(14)) + list(range(28,42))
    blocks = []
    for kind in (0,1):
        lam = (data["+",kind]+data["-",kind])/2
        full = recover_complex(lam)
        other = sorted(set(range(56))-set(indices))
        if full.extract(indices,other) != sp.zeros(28):
            raise RuntimeError("sign average does not reduce the tensor factor")
        blocks.append(full.extract(indices,indices))
    return blocks


def continuous(blocks,power,offset):
    eps = mp.mpf(2)**(-power)
    ell = mp.log(2)*power/2
    s = ell+offset
    v = mp.log(ell)
    first,second = [fast_time(lam,eps) for lam in blocks]
    Y = mp.expm(v*second)*mp.expm(s*first)
    # Return both the maximum modulus and an independent eigenpair residual.
    vals, vectors = mp.eig(Y,left=False,right=True)
    idx = max(range(len(vals)),key=lambda i: abs(vals[i]))
    w = vectors[:,idx]
    rho = abs(vals[idx])
    residual = mp.norm(Y*w-vals[idx]*w)/mp.norm(w)
    if residual > mp.mpf(10)**(-mp.mp.dps//2):
        raise RuntimeError("eigenpair residual too large")
    return rho, mp.log(rho)/(eps*(s+v)), residual


def calculate(digits=70):
    data1 = json.loads((ROOT/"examples"/"oscillator.json").read_text(encoding="utf-8"))
    data2 = load_original(ROOT/"examples"/"continuous.json")
    blocks = averaged_matrices(data2)
    rows = []
    with mp.workdps(digits):
        rho, rate = impulsive(data1)
        rows.append(("impulsive_finite", 8, "log(2)", rho-1,rate))
        print("finite word, power=8, rate =",mp.nstr(rate,18),flush=True)
        for power,offset,desc in ((36, mp.mpf("2.5"), "5/2"),
                                  (70, mp.log(2), "log(2)")):
            rho,rate,residual = continuous(blocks,power,offset)
            if rate * (1 if power==70 else -1) <= mp.mpf(".03"):
                raise RuntimeError("wrong sign at the sampled averaged period")
            rows.append(("continuous_mean_first_block",power,desc,rho-1,rate))
            print(f"sign average, power={power}, rate =",mp.nstr(rate,18),
                  "eigenpair residual =",mp.nstr(residual,4),flush=True)
        result = "word,negative_log2_epsilon,offset_from_ell,modulus_minus_one,rate\n"
        for kind,power,desc,excess,rate in rows:
            result += (f"{kind},{power},{desc},{mp.nstr(excess,17)},"
                       f"{mp.nstr(rate,17)}\n")
        return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--digits", type=int,default=70)
    args = parser.parse_args()
    if args.digits<55:
        parser.error("use at least 55 decimal digits for the small multipliers")
    args.output.write_text(calculate(args.digits),encoding="utf-8")

"""A finite two-spacing witness for Theorem B.1 using only timing.json.

Recover a factorization of the reset directly from the physical data. Work
at the original dimension for both matrix exponentials, then restrict to
the image of the reset for all powers and determinant signs.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from flint import arb, arb_mat, ctx
import sympy as sp

from interval_periods import power_two, require
from model import read_sparse

ROOT = Path(__file__).resolve().parents[1]


def physical_data():
    obj = json.loads((ROOT/"examples/timing.json").read_text(encoding="utf-8"))
    lam = read_sparse(obj["Lambda"])
    reset, = map(read_sparse, obj["R"])
    m = obj["ell"]
    # The pivot block is obtained from the leading rows of the fast block.
    # These two identities prove both rank and invariance of the range.
    rows = slice(m, m+14)
    read = reset[rows, :]
    inject = reset[:, rows]*reset[rows, rows].inv()
    require(inject*read == reset, "reset factorization")
    require(read*inject == sp.eye(14), "left inverse")
    return lam, m, read, inject


def ball_matrix(A):
    mat = arb_mat(*A.shape)
    for (i, j), value in A.todok().items():
        mat[i, j] = arb(int(value.p))/int(value.q)
    return mat


def check_rows(A, limit):
    bounds = [sum(abs(A[i,j]) for j in range(A.ncols())) for i in range(A.nrows())]
    require(all(x < limit for x in bounds), "a power should contract in infinity norm")
    print("upper row sum", max(x.upper() for x in bounds).str(14), flush=True)


def certificate(bits=512):
    lam, m, read, inject = physical_data()
    with ctx.workprec(bits):
        P, J, F = map(ball_matrix, (read, inject, lam))
        eps = arb(2)**(-70)
        for i in range(m):
            for j in range(lam.cols):
                F[i, j] *= eps
        s = 36*arb(2).log()
        tau = arb(3).log()
        a = P*(F*(s/(2**140))).exp()*J
        b = P*(F*tau).exp()*J
        many = power_two(a, 140)
        # Each individual gap, repeated alone, yields exponential decay.
        check_rows(power_two(many, 70), arb(1)/10)
        check_rows(power_two(b, 72), arb(1)/10)
        mixed = b*many
        duration = eps*(s+tau)
        z = (arb("0.07")*duration).exp()
        # A real monic polynomial negative at z has a real root above z.
        test = -mixed
        for i in range(mixed.nrows()):
            test[i, i] += z
        determinant = test.det()
        print("characteristic polynomial at the test point", determinant.str(15))
        require(determinant < 0, "strict expansion beyond rate 0.07")
    return (
        "Single-mode finite witness at epsilon = 2^-70, with the original 124 rows.\n"
        "Use 2^140 fast spacings of 36 log(2)/2^140, then one of log(3).\n"
        "One period in physical time is epsilon times (36 log(2)+log(3)).\n"
        "On the reset image, the short transfer raised to 2^210 and the long\n"
        "transfer raised to 2^72 each have infinity norm below 1/10.\n"
        "The mixed period has a positive real multiplier above exp(0.07 times\n"
        "the physical period). Its periodic rate therefore exceeds 0.07.\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--bits", type=int, default=512)
    args = parser.parse_args()
    args.output.write_text(certificate(args.bits), encoding="utf-8")

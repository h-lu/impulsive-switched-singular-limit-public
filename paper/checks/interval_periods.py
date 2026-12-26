"""Independent interval certificates for actual finite words.

Only the rational entries of the two JSON files and the specified dwells
enter these calculations. All matrix exponentials and powers use ball
arithmetic. In the no-reset case a degree-one comparison for the shifted
characteristic polynomial isolates an eigenvalue outside the unit circle.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from flint import acb, acb_mat, arb, ctx

from continuous import load_original, recover_complex
from model import read_sparse

ROOT = Path(__file__).resolve().parents[1]


def require(test, description):
    if not test:
        raise ArithmeticError(description)


def as_ball(x):
    # Converting via integer ratios avoids a binary64 rounding step.
    return arb(int(x.p)) / int(x.q)


def to_matrix(lam, eps):
    out = acb_mat(lam.rows,lam.cols)
    for (i,j), value in lam.todok().items():
        re, im = value.as_real_imag()
        out[i,j] = acb(as_ball(re),as_ball(im)) * (eps if i<lam.rows//2 else 1)
    return out


def power_two(A,k):
    for _ in range(k):
        A = A*A
    return A


def impulsive():
    obj = json.loads((ROOT/"examples"/"oscillator.json").read_text(encoding="utf-8"))
    lam = read_sparse(obj["Lambda"])
    reset0,reset1 = [read_sparse(z) for z in obj["R"]]
    eps = arb(1)/256
    s = arb(5)*arb(2).log()
    k = 22
    flow = (to_matrix(lam,eps)*(s/(2**k))).exp()
    # R1 R0 = R1, so the last outgoing label can be applied after R0.
    require(reset1*reset0 == reset1,"projection absorption")
    word = to_matrix(reset1,arb(1))*power_two(to_matrix(reset0,arb(1))*flow,k)
    # Rank <= 2. The two nonzero eigenvalues have sum tr(W) and
    # product ((tr W)^2-tr(W^2))/2. A negative determinant at 1
    # guarantees a real root >1.
    require(reset1.rank()==2, "rank two")
    tr = sum(word[i,i].real for i in range(lam.rows))
    square = word*word
    coeff = (tr*tr-sum(square[i,i].real for i in range(lam.rows)))/2
    discriminant = tr*tr-4*coeff
    require(1-tr+coeff < 0 and discriminant > 0 and tr > 0,
            "the expanding positive root is the spectral radius")
    larger = (tr+discriminant.sqrt())/2
    rate = larger.log()/(eps*s)
    require(rate > arb("0.0784") and rate < arb("0.0785"),"impulsive periodic rate")
    print("impulsive rate",rate.str(20),flush=True)
    return rate


def finite_continuous(k=52):
    dataset = load_original(ROOT/"examples"/"continuous.json")
    eps = arb(1)/(2**70)
    dwells = (25,3)
    total = sum(dwells)
    tau = eps*total
    parts=[]
    for j, duration in enumerate(dwells):
        step = arb(duration)/(2**(k+1))
        pos,neg = [to_matrix(recover_complex(dataset[sign,j]),eps)
                   for sign in ("+","-")]
        pair = (neg*step).exp()*(pos*step).exp()
        parts.append(power_two(pair,k))
    word = parts[1]*parts[0]
    center = acb(0,total).exp() * (tau*arb("0.08")).exp()
    radius = tau*arb("0.02")
    n = word.nrows()
    for i in range(n):
        word[i,i] -= center
    coeffs = word.charpoly()
    linear = coeffs[1].abs_lower()*radius
    rest = coeffs[0].abs_upper()+sum(coeffs[i].abs_upper()*radius**i
                                     for i in range(2,n+1))
    print("continuous comparison",linear.str(10),rest.str(10),flush=True)
    require(linear > rest, "linear term must dominate on the circle")
    require(linear > arb("1.80e-33") and rest < arb("3.1e-34"),
            "the claimed rational bounds on the shifted polynomial")
    rate = (center.abs_lower()-radius).log()/tau
    print("continuous lower periodic rate",rate.str(14),flush=True)
    require(rate>arb("0.059"), "disk separation")
    return linear,rest,rate


def certify(precision):
    with ctx.workprec(precision):
        impulsive()
        finite_continuous()
    return (
        "Verified using complex ball arithmetic on the original rational inputs.\n"
        "Two modes, epsilon = 2^-8. The rate of the specified word of 2^22 marks "
        "is in (0.0784, 0.0785).\n"
        "Four continuous modes, epsilon = 2^-70. For j=0,1 in order, split "
        "fast times 25 and 3 respectively into 2^52 pairs of equal alternating "
        "sign dwells, starting with + in each pair.\n"
        "The corresponding physical period is 28*2^-70. Its rate exceeds 0.059.\n"
        "On the test circle the linear term has modulus >1.80e-33 "
        "and the sum of the other moduli is <3.1e-34.\n"
        "The certificates are lower bounds on maximal growth. They do not "
        "certify stability or take a singular limit.\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("--bits",type=int,default=512)
    args = parser.parse_args()
    args.output.write_text(certify(args.bits),encoding="utf-8")

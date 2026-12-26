"""Rational bounds for the explicit all-signal sign result in Appendix A.

No matrix of size proportional to the power m is formed. The dyadic parameter
is represented by its exponent. This checks numerical inequalities in the
proof, leaving the bounds for all continuous evolutions to the manuscript.
"""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import argparse

from certify import require


def elementary_intervals():
    """Machin's formula and log(2)=2 atanh(1/3), using only rational arithmetic."""
    def atan_inv(d, n=24):
        partial = sum(Q((-1)**k, d**(2*k+1)*(2*k+1)) for k in range(n))
        error = Q(1, d**(2*n+1)*(2*n+1))
        return partial-error, partial+error

    a0, a1 = atan_inv(5)
    b0, b1 = atan_inv(239)
    pi_lo, pi_hi = 16*a0-4*b1, 16*a1-4*b0
    n = 36
    lo = 2*sum(Q(1, 3**(2*k+1)*(2*k+1)) for k in range(n))
    hi = lo + Q(2, 3**(2*n+1)*(2*n+1))*Q(9, 8)
    return pi_lo, pi_hi, lo, hi


def dyadic(j):
    p0, p1, l0, l1 = elementary_intervals()
    phase = j+Q(1, 2)
    lo = 16*phase*p0/l1 + Q(1, 2)
    hi = 16*phase*p1/l0 + Q(1, 2)
    n = lo.numerator//lo.denominator
    require(n == hi.numerator//hi.denominator, "unique rounded integer")
    phase_lo, phase_hi = n*l0/16-phase*p1, n*l1/16-phase*p0
    require(max(abs(phase_lo), abs(phase_hi)) < Q(1, 40), "phase")
    require(n*l0/2 >= 10**16, "ell lower bound")
    return n, phase_lo, phase_hi


def check_constants():
    # For ell>=L, q=exp(-ell/4)<=32/L**2 by exp(u)>=u^2/2.
    # Also epsilon*(1+ell)<=q and sqrt(delta)=q**2.
    L = 10**16
    q = Q(32, L**2)
    require(Q(L**2, 32)>=8*L, "D=exp(ell/4) >= 8 ell")
    require(10**3*q + 10**4*q < 1, "short interval")
    require(Q(1, 40)+Q(3, 64) < Q("0.072"), "phase cosine, e>8/3")
    require(2*L == 2*(10**8)**2 and Q(2, L) <= Q(2, 10**8)**2, "sqrt")
    require(1000*q+2000*(q+Q(2, 10**8)) < Q("0.001"), "long interval")
    require(Q("0.072")+Q("0.001")+Q(1, 2)<1, "absorption for S<=ell")
    require(Q("0.072")+Q("0.001")+Q("0.005")<Q("0.08"), "S>=ell")
    # c*x*y <= a*x^2 + c^2/(4a)*y^2. In the first use 1/S <= 2/ell.
    require(2*2000**2/(4*Q(1, 2)) == 4*10**6, "first quadratic remainder")
    require(2000**2/(4*Q("0.005")) == 2*10**8, "second quadratic remainder")
    # (1+D) exp(-D) <= 2 exp(-D/2). Divide the kernel remainder by epsilon.
    require(Q(2*10**9, L) + 4000*q**12 < Q(1, 600), "mass deficit")
    # v^j exp(-v/2) <= j! 2^j and exp(6) < 3^6.
    cost = sum(w*factorial(j)*2**j for j, w in ((1, 1), (2, 2), (3, 1)))
    require(cost*10**4 < 10**7 and 3**6<1000, "convolution")
    require(100+2*10**7*1000*3 < 10**11, "renewal")
    require(2+6+6+6 == 20, "scaled generator residual coefficient")
    bound = -Q(1, 8)+Q("0.08")+Q(1, 200)+2*q**8+2*10**12*q**2
    require(bound < -Q(1, 32), "physical rate")


def certificate():
    check_constants()
    j = 10**15
    n, lo, hi = dyadic(j)
    require(Q("-0.009225") < lo < hi < Q("-0.009224"), "decimal phase interval")
    return (
        "Rational comparisons for the four-mode all-signal upper bound\n"
        f"j = {j}, m = {n}, epsilon = 2^(-m)\n"
        "ell = m log(2)/2 > 10^16\n"
        "-0.009225 < ell/8 - (j+1/2) pi < -0.009224\n"
        "The constants in Corollary A.5 give lambda(epsilon) <= -1/32.\n"
        "The parameter is stored as an integer exponent. No time simulation is used.\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    text = certificate()
    args.output.write_text(text, encoding="utf-8")
    print(text, end="")

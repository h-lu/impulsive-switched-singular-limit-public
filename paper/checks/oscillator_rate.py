"""Enclose the full two-mode exponent at epsilon=2**(-m), m>=8.

Proposition 3.3 gives equality with a scalar supremum. We bound that
supremum on a dyadic partition using ball arithmetic and the curvature
of the two signed branches. See examples/README.md for the error proof.
No part of this calculation evaluates the four-mode exponent.
"""
from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
from pathlib import Path

from flint import arb, ctx

SAMPLE_EXPONENTS = (8, 15, 16, 28, 36, 51, 52, 70, 72517762269235137)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


@dataclass(frozen=True)
class Rate:
    m: int
    lower: int
    upper: int
    digits: int
    cells: int

    def decimal(self, numerator):
        whole, fraction = divmod(abs(numerator), 10**self.digits)
        sign = "-" if numerator < 0 else ""
        return f"{sign}{whole}.{fraction:0{self.digits}d}"

    def __str__(self):
        return (f"{self.decimal(self.lower)} < lambda(2^-{self.m})"
                f" < {self.decimal(self.upper)}")


def enclose(m, digits=15, bits=192):
    """Return strict rational bounds, or raise if precision is insufficient."""
    if not isinstance(m, int) or m < 8:
        raise ValueError("The finite-parameter formula requires integer m >= 8 here.")
    if digits < 1 or bits < 4 * digits + m.bit_length() + 32:
        raise ValueError("Choose positive digits and enough bits for the phase and tolerance.")
    with ctx.workprec(bits):
        eps = arb(2)**(-m)
        ell = arb(2).log()*m/2
        scale = 10**digits
        tolerance = arb(1)/(20*scale)
        require(eps*(ell+16) < arb(2)/25, "time bound for curvature")

        def value(u):
            r = (-u).exp()
            t = eps*(ell+u)
            f = r*(abs(((ell+u)/8).cos())-r)
            v = (t*f).log1p()/t
            require(v.is_finite(), "nonfinite endpoint")
            return v

        # Store exact dyadic lower bounds for the incumbent. Only a strict
        # interval comparison can eliminate a cell, even at a change of sign.
        left, right = arb(0), arb(16)
        first, last = value(left), value(right)
        best = arb(0).max(first.lower()).max(last.lower())
        work = deque([(left, right, first, last)])
        cells = 0
        while work:
            a, b, fa, fb = work.popleft()
            width = b-a
            require(width.is_exact() and width > 0, "increase --bits")
            upper = fa.upper().max(fb.upper()) + 12*width**2/8
            if upper < best+tolerance:
                cells += 1
                continue
            mid = (a+b)/2
            fm = value(mid)
            require(fm.rad() < tolerance/8, "increase --bits for endpoint bounds")
            best = best.max(fm.lower())
            work.append((a, mid, fa, fm))
            work.append((mid, b, fm, fb))

        require(arb(-16).exp() < best, "the tail has not been excluded")
        lower_rate = best-arb(1)/8
        upper_rate = lower_rate+tolerance
        midpoint = int((lower_rate*scale).mid().floor().unique_fmpz())
        lo, hi = midpoint-1, midpoint+2
        require(arb(lo)/scale < lower_rate and upper_rate < arb(hi)/scale,
                "strict rounding of rational endpoints")
        return Rate(m, lo, hi, digits, cells)


def certificate(exponents=SAMPLE_EXPONENTS, digits=15, bits=192):
    lines = [
        "Two impulsive modes. Full maximal exponent per unit physical time.",
        "Strict bounds from Proposition 3.3 and interval subdivision on [0,16].",
    ]
    for m in exponents:
        lines.append(str(enclose(m, digits, bits)))
    return "\n".join(lines)+"\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?")
    parser.add_argument("--m", type=int, nargs="+", default=SAMPLE_EXPONENTS)
    parser.add_argument("--digits", type=int, default=15)
    parser.add_argument("--bits", type=int, default=192)
    args = parser.parse_args()
    results = certificate(args.m, args.digits, args.bits)
    if args.output:
        args.output.write_text(results, encoding="utf-8")
    print(results, end="")

"""Recheck the strict rate brackets by a separate inequality and derivative.

There is no call to log1p or a curvature estimate in this verifier.
For a proposed bound b, let c=b+1/8, t=eps*s and s=ell+u. The comparison
with b reduces to comparing the signed branches of f with expm1(ct)/t.
The latter has derivative (c*exp(ct)-expm1(ct)/t)/s in u.
"""
from fractions import Fraction as Q
from pathlib import Path
import re
import unittest

from flint import arb, ctx

from oscillator_rate import SAMPLE_EXPONENTS, certificate, enclose

ROOT = Path(__file__).resolve().parents[1]


def verify_bracket(m, lo, hi):
    if not 8 <= m or not -Q(1,8) < lo < hi:
        raise ValueError("outside the comparison domain")
    with ctx.workprec(256):
        ell = m*arb(2).log()/2
        eps = arb(2)**(-m)
        low, high = (arb(q.numerator)/q.denominator+arb(1)/8 for q in (lo, hi))
        if not arb(-16).exp() < low:
            raise ArithmeticError("tail bound failed")
        witness = False
        stack = [(arb(8), arb(8))]
        while stack:
            mid, radius = stack.pop()
            if radius < arb(2)**(-128):
                raise ArithmeticError("inconclusive enclosure")
            # Evaluate at the center, then bound the variation on both sides.
            t = eps*(ell+mid)
            r = (-mid).exp()
            p = r*((ell+mid)/8).cos()
            val = (p-r*r, -p-r*r)
            goal = (low*t).expm1()/t
            if any(v > goal for v in val):
                witness = True
            x = arb(mid, radius)
            s = ell+x
            tx = eps*s
            decay = (-x).exp()
            slope = -decay*((s/8).cos()+(s/8).sin()/8)
            deriv = (slope+2*decay**2, -slope+2*decay**2)
            unresolved = False
            for c in ([high] if witness else [low, high]):
                threshold = (c*t).expm1()/t
                threshold_deriv = (c*(c*tx).exp()-(c*tx).expm1()/tx)/s
                for v, dv in zip(val, deriv):
                    if not v + abs(dv-threshold_deriv)*radius < threshold:
                        unresolved = True
            if unresolved:
                stack.extend([(mid-radius/2, radius/2), (mid+radius/2, radius/2)])
        return witness


class RateChecks(unittest.TestCase):
    def test_curvature_bound(self):
        # H(f,t)=int_0^f (1+tv)^(-1)dv. On [0,16], |f|<=2, |f'|<=4,
        # |f''|<=6 for either signed branch, with t<=2/25 and 1+tf>=21/25.
        t, den, eps = Q(2,25), Q(21,25), Q(1,256)
        self.assertLess((4*Q(7,10)+16)/256, t)
        self.assertLess(6/den+t*16/den**2+2*eps*2*4/den**2
                        +eps**2*16/(3*den**3), 12)

    def test_all_strict_rational_bounds(self):
        saved = (ROOT/"examples/rates.txt").read_text(encoding="utf-8")
        self.assertEqual(saved, certificate())
        rows = saved.splitlines()[2:]
        self.assertEqual(len(rows), len(SAMPLE_EXPONENTS))
        for expected, row in zip(SAMPLE_EXPONENTS, rows):
            match = re.fullmatch(r"(-?\d+\.\d+) < lambda\(2\^-(\d+)\) < (-?\d+\.\d+)", row)
            self.assertIsNotNone(match)
            lo, m, hi = match.groups()
            self.assertEqual(int(m), expected)
            self.assertEqual(Q(hi)-Q(lo), Q(3,10**15))
            self.assertTrue(verify_bracket(int(m), Q(lo), Q(hi)), row)

    def test_out_of_scope_and_precision(self):
        with self.assertRaises(ValueError):
            enclose(7)
        with self.assertRaises(ValueError):
            enclose(2**100, bits=128)
        for m in (8, 36, 70):
            a = enclose(m)
            b = enclose(m, digits=30, bits=256)
            self.assertLess(a.lower*10**15, b.lower)
            self.assertLess(b.upper, a.upper*10**15)


if __name__ == "__main__":
    unittest.main()

"""Checks for the trace estimate, the unbounded mark count and Corollary A.5."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import unittest

import numpy as np
from scipy.linalg import expm
import sympy as sp

from stable_phase import certificate, dyadic

ROOT = Path(__file__).resolve().parents[1]


class HorizonChecks(unittest.TestCase):
    def test_newton_and_geometric_weights(self):
        # Dimension bounds in the recurrence, checked for integer dimensions.
        for d in range(2, 65):
            factor = sum(Q(comb(d, j), (2*d)**j) for j in range(1, d+1))
            self.assertLess(factor, 1)
            bound = d * Q(7, 3)
            # Newton recursion with all power sums bounded by d*D.
            value = Q(1)
            accumulated = value
            for j in range(1, d+1):
                value = accumulated*bound/j
                accumulated += value
                self.assertLessEqual(value, bound**j)

    def test_discounted_recurrence_noninvertible_resets(self):
        # E has repeated eigenvalues at the spectral boundary, and the
        # reset is singular and does not commute with the generator.
        for d in range(2, 7):
            shift = sp.zeros(d)
            for i in range(d-1):
                shift[i, i+1] = i+2
            R = sp.zeros(d)
            R[-1, 0] = 1
            h = sp.Rational(1, d)
            v = h/3
            def flow(t):
                return sum(((t*shift)**k/sp.factorial(k) for k in range(d)), sp.zeros(d))
            E = flow(h)
            self.assertNotEqual(R*E, E*R)
            self.assertEqual(R**2, sp.zeros(d))
            coefficients = E.charpoly().all_coeffs()
            values = [R*flow(v+k*h) for k in range(2*d+2)]
            for n in range(d, len(values)):
                recurrence = sum((-coefficients[j]*values[n-j]
                                  for j in range(1, d+1)), sp.zeros(d))
                self.assertEqual(recurrence, values[n])

    def test_switching_supremum_in_trace_criterion(self):
        # Example 5.2. The constant mode alone gives the wrong trace test.
        for eps in (0.25, 0.01, 0.0001):
            A, B = (np.array([[0.5, -h], [h/eps, -1/eps]]) for h in (1, -1))
            limit = np.sqrt(np.e)*(np.sqrt(np.e)+np.exp(-1/eps))/2
            trace = []
            for k in (2, 8, 20):
                n = 2**k
                cycle = expm(B/(2*n)) @ expm(A/(2*n))
                trace.append(np.sqrt(np.e)*abs(np.trace(np.linalg.matrix_power(cycle, n)))/2)
            self.assertGreater(trace[-1], 1.35)
            self.assertLess(abs(trace[-1]-limit), 5e-6)
            self.assertLess(abs(trace[-1]-limit), abs(trace[0]-limit))

    def test_explicit_stable_phase(self):
        self.assertEqual(certificate(), (ROOT/"examples/stable-phase.txt").read_text(encoding="utf-8"))
        m, _, _ = dyadic(10**15)
        self.assertEqual(m, 72517762269235137)

    def test_constants_of_gap_estimate(self):
        # Strict scalar comparisons used in the short, intermediate and
        # long gap estimates. U is controlled analytically in the paper.
        from continuous import couplings, D0
        V = couplings()[0]
        err = V*(D0+sp.I*sp.eye(2))-sp.eye(2)
        self.assertLess((V.conjugate().T*V).trace().simplify(), 2**2)
        self.assertLess((err.conjugate().T*err).trace().simplify(), 7**2)
        self.assertLess(56+16+10, 10**3)
        self.assertLessEqual(3+14*2, 32)
        self.assertLess(32*2, 100)


if __name__ == "__main__":
    unittest.main()

"""Regression tests for clocks, observation, perturbation and cut conventions.

Exact examples use rational matrices, formal variables and elementary limits.
The window and grid fixtures check finite products numerically. They cannot
establish the uniform inequalities over all words in the paper.
"""
import unittest

import numpy as np
from scipy.linalg import expm
import sympy as sp

from grid import grid_words


class LimitingRegimes(unittest.TestCase):
    def test_endpoint_changes_with_different_slow_dimensions(self):
        """Compare a marked word directly and in the moving coordinates of §2.4."""
        I = sp.eye(3)
        modes = [
            (1, sp.Matrix([[1, 1, 0], [0, 1, 0], [0, 0, 1]]),
             -sp.diag(1, 2), sp.Matrix([1, -3]), sp.diag(1, 1, 0)),
            (2, sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]]),
             -sp.diag(3), sp.Matrix([[2, -1]]),
             sp.Matrix([[0, 1, 0], [0, 0, 1], [1, 0, 0]])),
        ]
        changes, flows, resets = [], [], []
        for ell, P, D, C, R in modes:
            lower = D.inv() * C
            T = (I[:ell, :].col_join(lower.row_join(sp.eye(3-ell)))) * P
            F = P.inv() * sp.zeros(ell, 3).col_join(C.row_join(D)) * P
            self.assertEqual(T*F*T.inv(), sp.diag(sp.zeros(ell), D))
            self.assertEqual(T.inv()[:, :ell], P.inv()*sp.eye(ell).col_join(-lower))
            changes.append(T)
            flows.append((sp.log(2)*F).exp())
            resets.append(R)
        # Two successive dwells with the same label are separated by a mark.
        word = [0, 1, 1, 0]
        terminal = 1
        X, Y = I, I
        for i, j in zip(word, word[1:] + [terminal]):
            ell, _, D, _, _ = modes[i]
            Z = sp.diag(sp.eye(ell), (sp.log(2)*D).exp())
            X = resets[i] * flows[i] * X
            Y = changes[j] * resets[i] * changes[i].inv() * Z * Y
        self.assertNotEqual(X, sp.zeros(3))
        self.assertEqual(Y, changes[terminal]*X*changes[word[0]].inv())

    def test_unfinished_flow_and_marked_growth(self):
        """At z=0 the slow coordinate survives in a flow without a final mark."""
        r = sp.diag(0, 1)
        x, y = sp.symbols("x y", positive=True)
        # x,y equal exp(-2s) for the two successive positive fast lengths.
        self.assertEqual(r*sp.diag(1, y)*r*sp.diag(1, x), sp.diag(0, x*y))
        self.assertEqual(max(sp.diag(1, sp.Rational(1, 4)).eigenvals()), 1)
        # A zero reset loses the entire constant-mode contribution to the trace.
        z, s = sp.symbols("z s", positive=True)
        for a in [-1, 1]:
            flow = sp.diag(sp.exp(a*z*s), sp.exp(-2*s))
            self.assertEqual((sp.zeros(2)*flow).trace(), 0)
            self.assertEqual(sp.simplify(sp.log(flow[0, 0])/(z*s)), a)

    def test_shrinking_physical_word(self):
        """Example 2.6 repeated n times at physical duration 1/n (§4)."""
        r = sp.Matrix([[1, 0, 0], [1, 4, -4], [1, 4, -4]])
        J = sp.Matrix([[1, 0], [0, 1], [0, 1]])
        x = sp.Symbol("x")
        U = r*sp.diag(x, sp.Rational(1, 2), sp.Rational(1, 4))
        M = sp.Matrix([[x, 0], [x, 1]])
        self.assertEqual(U*J, J*M)
        for n in (1, 2, 3, 9, 32):
            self.assertEqual(sp.expand((M**n)[1, 0]), sum(x**k for k in range(1, n+1)))
        # x=exp(-1/n^2). Write t=1/n before taking the elementary limit.
        t = sp.Symbol("t", positive=True)
        delta = (1-sp.exp(-t))/(sp.exp(t**2)-1)-1/t
        self.assertEqual(sp.limit(delta, t, 0, dir="+"), -sp.Rational(1, 2))

    def test_cuts_keep_exactly_the_original_resets(self):
        """Left and right limits at coincident cuts with noncommuting resets."""
        # All endpoints are dyadic to avoid spurious micro-intervals.
        durations = (0.25, 0.5, 0.25, 0.5)
        labels = (0, 1, 1, 0)
        modes = (
            (np.array([[0., 0.], [0., -1.]]),
             np.array([[0.5, 0.25], [0., 0.]]), np.array([[0., 1.], [1., 0.]])),
            (np.array([[0., 0.], [1., -2.]]),
             np.array([[-0.25, -0.5], [0., 0.]]), np.diag([1., -1.])),
        )
        width, eps = 0.5, 0.125

        def transfer(z):
            X = np.eye(2)
            a = 0.0
            for duration, label in zip(durations, labels):
                F, G, R = modes[label]
                b = a + duration
                u = min(b, max(a, z))
                v = min(b, max(a, z+width))
                X = R @ expm((b-v)*F) @ expm((v-u)*(F+eps*G)) @ expm((u-a)*F) @ X
                a = b
            return X

        expected = np.eye(2)
        for j, (length, label) in enumerate(zip(durations, labels)):
            F, G, R = modes[label]
            expected = R @ expm(length * (F + (eps if j == 1 else 0)*G)) @ expected
        np.testing.assert_allclose(transfer(0.25), expected, atol=2e-15, rtol=0)
        # z=0.25 and z+width=0.75 are both marks. Include both boundary windows.
        for z in (0., 0.25, 0.5, 0.75, 1.):
            at_mark = transfer(z)
            for jump in (-2**-22, 2**-22):
                if 0 <= z+jump <= 1:
                    self.assertLess(np.linalg.norm(transfer(z+jump)-at_mark, 2), abs(jump))
        self.assertGreater(np.linalg.norm(modes[0][2] @ expected - expected, 2), 0.1)

    def test_grid_normalizes_physical_rate(self):
        """At R=0 only one uninterrupted grid word survives."""
        F = np.diag([0., -1.])
        for a in (-0.5, 0.5):
            G = np.diag([a, 0.])
            for z in (0.25, 0.375, 0.5):
                T, N = 2, 4
                products = list(grid_words([(F, G, np.zeros((2, 2)))], T, N, 1, z))
                surviving = [X for X in products if np.any(X)]
                self.assertEqual(len(surviving), 1)
                norm = np.linalg.norm(surviving[0], 2)
                rate = (norm**(1/N)-1)/(T/N)
                self.assertAlmostEqual(rate, z*a, places=12)
                self.assertAlmostEqual(rate/z, a, places=12)

    def test_modulus_before_poisson_integration(self):
        """Compute the variation of complex weights summed over all simplices."""
        b, R = sp.symbols("b R", positive=True)
        h = 1 + sp.I*b
        nu = sp.sqrt(1+b**2)
        self.assertEqual(sp.Abs(h), nu)
        for k in (0, 1, 2, 7):
            density = sp.exp(-nu*R) * nu**k
            weight = sp.exp(-h*R)*h**k
            self.assertEqual(sp.simplify(weight*weight.conjugate()
                             - (sp.exp((nu-1)*R)*density)**2), 0)
        # The volume of the k-point simplex is R**k/k!.
        self.assertEqual(sp.simplify(sp.exp(-R)*sp.exp(nu*R)
                                     - sp.exp((nu-1)*R)), 0)
        self.assertGreater(sp.exp((nu-1)*R).subs({R: 1, b: 1}), 1)


if __name__ == "__main__":
    unittest.main()

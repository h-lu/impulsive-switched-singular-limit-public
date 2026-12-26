"""Exact algebraic checks and independent floating-point regression tests.

Run from the project root via python3 -m unittest discover -s checks -v.
A numerical tolerance is never used in the symbolic checks.
"""
import json
from pathlib import Path
import unittest

import mpmath as mp
import numpy as np
from scipy.linalg import expm
import sympy as sp

from model import G, M, OMEGA, export, read_sparse, virtual_matrices
from certify import certificate

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "examples" / "oscillator.json"


def read_original():
    obj = json.loads(DATA.read_text(encoding="utf-8"))
    return (sp.Matrix(read_sparse(obj["Lambda"])),
            [sp.Matrix(read_sparse(r)) for r in obj["R"]])


class ExactChecks(unittest.TestCase):
    def test_input_and_reductions(self):
        self.assertEqual(DATA.read_text(encoding="utf-8"), export())
        lam, rs = read_original()
        self.assertEqual(lam.shape, (56, 56))
        slow, cross = lam[:28, :28], lam[:28, 28:]
        feed, fast = lam[28:, :28], lam[28:, 28:]
        self.assertEqual(feed, fast)
        a = sp.Symbol("a")
        expected = (a+1)**4 * (a+3)**8 * ((a+2)**2 + OMEGA**2)**8
        self.assertEqual(fast.charpoly(a).as_expr(), expected.expand())
        self.assertEqual(slow-cross*fast.inv()*feed, -M * sp.eye(28))
        graph = sp.eye(28).col_join(-fast.inv()*feed)
        for r in rs:
            self.assertEqual(r * graph, sp.zeros(56, 28))
            self.assertEqual(r**2, r)
        self.assertEqual(rs[0] * rs[1], rs[1])
        self.assertEqual(rs[1] * rs[0], rs[1])
        self.assertEqual([r.rank() for r in rs], [14, 2])
        # Transform to fast time in y,z coordinates directly from stored matrices.
        I, Z = sp.eye(28), sp.zeros(28)
        change = I.row_join(Z).col_join(I.row_join(I))
        eps = sp.Symbol("eps", positive=True)
        B = change * sp.diag(eps*I, I) * lam * change.inv()
        F, A, J, H = virtual_matrices()
        D = sp.diag(F-sp.eye(14), F-sp.eye(14))
        D[14:, :14] = sp.eye(14)
        C = sp.diag(A,A)
        self.assertEqual(B[:28, :28], -eps*M*I)
        self.assertEqual(B[:28, 28:], eps*C)
        self.assertEqual(B[28:, :28], -eps*M*I)
        self.assertEqual(B[28:, 28:], D+eps*C)
        inj = sp.zeros(28,14).col_join(sp.eye(14)).col_join(sp.eye(14))
        read = sp.zeros(14,42).row_join(sp.eye(14))
        for r, q in zip(rs, [sp.eye(14), J*H]):
            self.assertEqual(change*r*change.inv(), inj*q*read)
            self.assertEqual(read*inj, sp.eye(14))
            self.assertEqual(q*read*B*inj, q*(F+eps*A))

    def test_port_identity_by_ode(self):
        F, A, J, H = virtual_matrices()
        s, eps = sp.symbols("s eps", real=True, positive=True)
        self.assertEqual(H*J, sp.eye(2))
        L = -sp.eye(2) + OMEGA*sp.Matrix([[0,-1],[1,0]])
        R = sp.exp(-s)*sp.Matrix([[sp.cos(OMEGA*s), -sp.sin(OMEGA*s)],
                                  [sp.sin(OMEGA*s), sp.cos(OMEGA*s)]])
        self.assertEqual((R.diff(s)-L*R).applyfunc(sp.simplify), sp.zeros(2))
        # Verify the entire 14-by-2 injection trajectory, including its sign.
        E = sp.eye(2)
        ca = R[:,0] * E[:,1].T
        cb = R[:,0] * E[:,0].T
        X = sp.Matrix.vstack(E, sp.exp(-2*s)*E, s*sp.exp(-2*s)*E,
                             ca, s*ca, cb, eps*s*cb)
        self.assertEqual(X.subs(s,0),J)
        err = X.diff(s) - (F + eps*A + eps*G*sp.eye(14))*X
        self.assertEqual(err.applyfunc(sp.simplify),sp.zeros(14,2))
        projected = ((1-s*sp.exp(-2*s))*E + s*sp.exp(-s)*sp.cos(OMEGA*s)
                     * sp.Matrix([[0,1],[eps,0]]))
        self.assertEqual(H*X,projected)
        W = sp.diag(sp.sqrt(eps),1)
        balance = W*projected*W.inv()
        self.assertEqual(balance, balance.T)

    def test_fast_power_shear(self):
        n = sp.Symbol("n", integer=True, positive=True)
        a, b = sp.symbols("a b")
        shear = sp.Matrix([[a,b],[0,a]])
        self.assertEqual(shear**n, sp.Matrix([[a**n,n*a**(n-1)*b],[0,a**n]]))

    def test_small_examples(self):
        eps, h, b, t = sp.symbols("eps h b t", positive=True)
        P = sp.diag(1,eps)
        B = sp.Matrix([[sp.Rational(1,2),-h],[h/eps,-1/eps]])
        self.assertEqual(P*B+B.T*P, sp.diag(1,-2))
        R = sp.Matrix([[0,1,0],[0,0,1],[1,0,0]])
        self.assertEqual(R**3, sp.eye(3))
        self.assertEqual(R[:2,:2]**2, sp.zeros(2))
        L = (R**2)[:2,:2] * sp.Matrix([[1,b*t],[0,1]])
        self.assertEqual(L.trace(), b*t)
        self.assertEqual(L.det(), 0)

    def test_certificate(self):
        self.assertEqual(certificate(),
                         (ROOT / "examples" / "certificate.txt").read_text(encoding="utf-8"))

    def test_visible_projection(self):
        R = sp.Matrix([[1,0,0], [1,4,-4], [1,4,-4]])
        Pi = sp.diag(1,0,0)
        q = sp.Matrix([[1,0,0]])
        W = R*sp.diag(1,sp.Rational(1,2),sp.Rational(1,4))
        self.assertEqual(R**2,R*Pi)
        self.assertEqual(R**3,R**2)
        self.assertEqual((R*Pi)**2,R*Pi)
        self.assertEqual(q*W,q)
        n = sp.Symbol("n",integer=True,positive=True)
        seed = R*Pi*sp.Matrix([1,0,0])
        self.assertEqual(W**n*seed,sp.Matrix([1,n+1,n+1]))

    def test_rotation_lag_zero_endpoint(self):
        eps,xi,c = sp.symbols("eps xi c")
        I = sp.eye(2)
        J = sp.Matrix([[0,-1],[1,0]])
        poly = ((xi*I-(1-c)*J).row_join(-c*J)
                .col_join((-I).row_join((1+eps*xi)*I))).det()
        f = (xi-sp.I*(1-c))*(1+eps*xi)-sp.I*c
        self.assertEqual((poly-f*f.subs(sp.I,-sp.I)).expand(),0)
        rate = (-f.diff(eps)/f.diff(xi)).subs({eps:0,xi:sp.I})
        self.assertEqual(rate.simplify(),c)

    def test_decision_reduction(self):
        B = sp.Matrix(2, 2, sp.symbols("a:4"))
        C = sp.Matrix(2, 2, sp.symbols("b:4"))
        I = sp.eye(2)
        J = I.col_join(I)
        H = 4*I.row_join(-I)
        self.assertEqual(J*B*H*J*C*H, sp.zeros(4))
        x = sp.Symbol("x")
        self.assertEqual(H * sp.diag(x*I,x**2*I) * J, 4*(x-x**2)*I)
        self.assertEqual((1-4*(x-x**2) - (1-2*x)**2).expand(), 0)


class NumericalChecks(unittest.TestCase):
    def test_convolution_bound_and_short_repeats(self):
        lam, rs = read_original()
        F, A, J, H = map(lambda x: np.array(x,dtype=float), virtual_matrices())
        d = 14
        injection = np.vstack((np.zeros((2*d,d)),np.eye(d),np.eye(d)))
        read = np.hstack((np.zeros((d,d)),np.eye(d),np.zeros((d,d)),np.eye(d)))
        np.testing.assert_allclose(injection@read, np.array(rs[0],float),atol=1e-15)
        for eps in (0.1,0.01,0.001):
            generator = np.diag([eps]*28+[1.0]*28)@np.array(lam,float)
            B = F + eps*A
            Q = J@H
            bound = 0
            for s in (0.03,0.25,1.0,3.0,12.0,50.0):
                actual = read @ expm(s*generator) @ injection
                ideal = (1+s)*np.exp(-s)*expm(s*B)
                scale = eps**2*np.exp(-eps*s/2)*min(s*s,1)
                bound = max(bound,np.linalg.norm(actual-ideal,2)/scale)
            self.assertLess(bound,10)
            errors=[]
            total=2.5
            for n in (8,32,128,512,2048):
                one = read @ expm(total/n*generator) @ injection
                true_limit = Q @ expm(total*B)
                errors.append(np.linalg.norm(Q@np.linalg.matrix_power(one,n)-true_limit,2))
            self.assertTrue(all(b < .4*a for a,b in zip(errors,errors[1:])),errors)
            self.assertLess(errors[-1],0.01)
            print(f"\n  eps={eps:g}, sampled scaled residual <= {bound:.5g}, "
                  f"pulse limit errors 8..2048 = {errors[0]:.5g}..{errors[-1]:.5g}")

    def test_log_periodic_formula(self):
        # Work in u and use log1p.  Ordinary subtraction of eigenvalues near 1
        # is inaccurate when the physical period is extremely short.
        with mp.workdps(100):
            omega = gamma = mp.mpf(1)/8
            for k in (1,2,5,12):
                phi = mp.pi-omega*mp.log(2)
                ell = (k*mp.pi+phi)/omega
                eps = mp.exp(-2*ell)
                s = ell + mp.log(2)
                base = mp.exp(-s)
                z = -base**2 + mp.sqrt(eps)*base*abs(mp.cos(omega*s))
                self.assertAlmostEqual(float(z/eps),.25,places=13)
                lower = -gamma + mp.log1p(s*z)/(s*eps)
                self.assertGreater(lower,mp.mpf(".124"))
                self.assertLessEqual(lower, gamma+mp.mpf("1e-90"))
                self.assertLess(omega/mp.e - gamma, -mp.mpf(".079"))
                print(f"\n  phase peak k={k}, eps={mp.nstr(eps,7)}, "
                      f"auxiliary lower witness={mp.nstr(lower,12)}")


if __name__ == "__main__":
    unittest.main(verbosity=2)

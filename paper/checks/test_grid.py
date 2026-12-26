"""Small independent enumerations to check the impulse and sampling conventions."""
import itertools
import unittest

import numpy as np
from scipy.linalg import expm, expm_frechet

from grid import grid_norm, grid_words


MODES = [
    (np.diag([0.,-1.]), np.array([[-1.,2.],[0.,0.]]), np.array([[0.,1.],[1.,0.]])),
    (np.array([[-2.,1.],[0.,0.]]), np.array([[0.,0.],[.5,-.75]]), np.diag([1.,0.])),
]


def reference_words(modes,T,N,eps):
    # Independent composition enumeration, with at most one additional reset
    # in each gap. Used only at depth 1.
    eye = np.eye(2)
    pure = [eye] + [r for _,_,r in modes]
    for cuts in itertools.product([0,1],repeat=N-1):
        pos = [0] + [j+1 for j,b in enumerate(cuts) if b] + [N]
        for labels in itertools.product(range(len(modes)),repeat=len(pos)-1):
            for gaps in itertools.product(pure,repeat=len(labels)):
                v = gaps[0]
                for j,i in enumerate(labels):
                    f,a,r = modes[i]
                    v = np.linalg.matrix_power(eye+(T/N)*(f+eps*a),pos[j+1]-pos[j]) @ v
                    if j+1 < len(labels):
                        v = gaps[j+1] @ r @ v
                yield v
                for g in pure:
                    yield g @ r @ v


class GridChecks(unittest.TestCase):
    def test_all_boundaries_and_free_resets(self):
        args = (MODES,.75,3,.25)
        def signature(items):
            return {tuple(mat.round(11).ravel()) for mat in items}
        left = signature(grid_words(*args[:3],1,args[3]))
        right = signature(reference_words(*args))
        self.assertSetEqual(left,right)
        print(f"\n  matched {len(left)} distinct grid products")

    def test_no_unmarked_switching(self):
        # With a zero reset every switched trajectory is zero. This excludes
        # the larger products one would get by changing labels without a mark.
        eye = np.eye(2)
        zero = np.zeros((2,2))
        upper = np.array([[0.,4.],[0.,0.]])
        modes = [(a,zero,zero) for a in [upper,upper.T]]
        v = grid_norm(modes,1,4,0,1)
        self.assertAlmostEqual(v,np.linalg.norm(eye+upper,2),places=12)
        self.assertGreater(np.linalg.norm(((eye+upper.T/4)@(eye+upper/4))@(
                           (eye+upper.T/4)@(eye+upper/4)),2),v)

    def test_sampling_first_variation(self):
        # One cell cut by several marks. Evaluate the expectation by summing
        # over the location of its only sampled interval.
        times = [.02,.31,.08,.04,.27,.06,.22]
        labels = [0,1,1,0,1,0,0]
        eps = .25
        ident = np.eye(2)
        average = np.zeros_like(ident)
        exact0,derivative = ident,np.zeros_like(ident)
        for i,dt in zip(labels,times):
            f,a,r = MODES[i]
            # The same pure reset may occur twice consecutively.
            derivative = r @ (derivative+dt*(f+eps*a)@exact0)
            exact0 = r @ exact0
        for index,dt in enumerate(times):
            value = ident
            for j,i in enumerate(labels):
                f,a,r = MODES[i]
                if index == j:
                    value = (ident+sum(times)*(f+eps*a))@value
                value = r @ value
            average += dt*value / sum(times)
        np.testing.assert_allclose(average,exact0+derivative,atol=2e-15)
        self.assertGreater(np.linalg.norm(derivative),.001)

    def test_moving_window_average(self):
        # At equispaced fast cells, average all translated derivatives.
        # Compare with the derivative of the entire ordered product.
        rng = np.random.default_rng(24122026)
        E, A = [], []
        for j in range(2):
            f = np.array([[0.,0.],[2*j-1.,-1.]])
            a = np.array([[.5,1.-2*j],[0.,0.]])
            u,v = expm_frechet(f,a)
            E.append(u)
            A.append(v)
        width = 13
        for count in (128,512,4096):
            marks = rng.integers(0,2,size=count)
            prefix = [np.eye(2)]
            derivative = np.zeros((2,2))
            for i in marks:
                derivative = E[i]@derivative + A[i]@prefix[-1]
                prefix.append(E[i]@prefix[-1])
            suffix = np.eye(2)
            terms = np.zeros((count,2,2))
            for k in reversed(range(count)):
                i = marks[k]
                terms[k] = suffix@A[i]@prefix[k]
                suffix = suffix@E[i]
            np.testing.assert_allclose(derivative,terms.sum(axis=0),rtol=1e-11,atol=1e-10)
            moving = np.lib.stride_tricks.sliding_window_view(terms,width,axis=0)
            avg = moving.mean(axis=(0,3))
            err = np.linalg.norm(avg-derivative/count,2)
            self.assertLess(err,2*width/count*np.linalg.norm(terms,axis=(1,2)).max())

    def test_short_interval_rounding_remainder(self):
        # More marks than grid cells, including very short intervals.
        times = np.array([.001,.00002,.1,.07,.013,.006,.005,.031])
        labels = [0,1,1,0,0,1,0,1]
        times /= times.sum()
        rates=[]
        for h in (.04,.02,.01,.005):
            cur, first, true = np.eye(2),np.zeros((2,2)),np.eye(2)
            for i,w in zip(labels,times):
                f,a,r = MODES[i]
                g = f+.25*a
                true = r@expm(w*h*g)@true
                first = r@(first+w*h*g@cur)
                cur = r@cur
            rates.append(np.linalg.norm(true-cur-first,2)/h**2)
        self.assertLess(max(rates),5)
        self.assertGreater(min(rates),.001)


if __name__ == "__main__":
    unittest.main(verbosity=2)

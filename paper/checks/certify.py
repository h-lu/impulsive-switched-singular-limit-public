"""Rational enclosures for Corollary 3.4 and the explicit periodic signal.

All comparisons use fractions.Fraction. No library transcendental evaluator or
floating-point input participates in the certificate. The proof identifying
the optimizer, the full exponent and the error bounds is in the paper.
"""
from fractions import Fraction as Q
from math import factorial
import argparse
from pathlib import Path


def require(test, description):
    if not test:
        raise ArithmeticError(description)


def series(x, odd, hyperbolic, terms=20):
    """Enclose sin, cos, sinh or cosh at rational 0<=x<=6/5.

    After the first omitted term, the unsigned tail ratio is at most
    x^2 / ((degree+1)(degree+2)), where degree is that term's degree.
    """
    require(isinstance(x, Q) and 0 <= x <= Q(6, 5), "series domain")
    start = int(odd)
    signs = 1 if hyperbolic else -1
    total = sum(signs**k * x**(2*k+start) / factorial(2*k+start)
                for k in range(terms))
    degree = 2*terms + start
    ratio = x**2 / ((degree+1)*(degree+2))
    remainder = x**degree / factorial(degree) / (1-ratio)
    return total-remainder, total+remainder


def monotone_root_sign(v):
    """Multiply tanh(v) tan(v/8)-1/8 by cosh(v) cos(v/8)>0."""
    sh0, sh1 = series(v, True, True)
    ch0, ch1 = series(v, False, True)
    si0, si1 = series(v/8, True, False)
    co0, co1 = series(v/8, False, False)
    require(min(sh0,ch0,si0,co0)>0, "positive factors")
    return sh0*si0-ch1*co1/8, sh1*si1-ch0*co0/8


def endpoint():
    lo = Q(1193485440671724636, 10**18)
    hi = lo + Q(1, 10**18)
    require(monotone_root_sign(lo)[1] < 0, "lower root bound")
    require(monotone_root_sign(hi)[0] > 0, "upper root bound")
    # On the bracket sin(v/8) and cosh(v) are positive and increasing.
    low = (series(lo/8,True,False)[0]/(2*series(hi,False,True)[1]))**2
    high = (series(hi/8,True,False)[1]/(2*series(lo,False,True)[0]))**2
    require(Q(1702981126830401,10**18)<low<high<Q(1702981126830402,10**18),
            "minimum P")
    return lo,hi,low-Q(1,8),high-Q(1,8)


def elementary_bounds():
    """Alternating atan, positive atanh, Machin's identity and log(2)."""
    def atan(x, terms=7):
        s = sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(terms))
        w = x**(2*terms+1)/(2*terms+1)
        return s-w, s+w

    a, b = atan(Q(1,5))
    c, d = atan(Q(1,239))
    pi0, pi1 = 16*a-4*d, 16*b-4*c
    x = Q(1,3)
    log0 = 2*sum(x**(2*k+1)/(2*k+1) for k in range(8))
    log1 = log0+2*x**17/(17*(1-x**2))
    require(Q("3.14")<pi0<pi1<Q(22,7), "pi")
    require(Q(".693")<log0<log1<Q(".694"), "log 2")
    return pi0, pi1, log0, log1


def finite_signs():
    p0,p1,l0,l1 = elementary_bounds()
    # e>8/3 follows by the first four terms of its power series.
    e0 = sum(Q(1,factorial(k)) for k in range(4))
    require(e0==Q(8,3),"lower bound on e")
    require(max(abs(9*l0/4-p1/2),abs(9*l1/4-p0/2))<Q(1,64),"negative phase")
    require(Q(1,64)+1/(8*e0)==Q(1,16),"negative rate")
    require(36*l1<25,"positive dwell")
    require(max(abs(36*l0/8-p1),abs(36*l1/8-p0))<Q(1,32),"positive phase")
    f0 = Q(1,4)-Q(1,4096)
    require(f0-Q(1,2**70)*25*Q(1,4)**2/2>Q(3,16),"positive rate")
    eps = Q(1,256)
    require(27*eps/2<Q(1,2), "convolution series")
    # sqrt(2)<3/2 and e<3, by squares and the positive exponential series.
    require(243*Q(3,2)*eps/16<Q(1,6),"uniform cancellation of the error")
    require(81*Q(3,2)*eps**2<Q(1,6),"Euclidean contraction")
    t0,t1 = 3*eps,4*eps
    require(3<5*l0<5*l1<4,"witness period length")
    require(Q(1,16)-3*t1/128>Q(1,17),"witness separation")
    require(3*16*4**2/Q(2**22)<t0/17,"witness perturbation")
    return True


def certificate():
    lo, hi, rate_lo, rate_hi = endpoint()
    require(Q("1.193485440671724636")==lo<hi==Q("1.193485440671724637"),"root decimals")
    require(Q("-.123297018873169599") < rate_lo < rate_hi
            < Q("-.123297018873169598"), "endpoint decimals")
    finite_signs()
    return (
        "Exact rational comparisons for the oscillator\n"
        "1.193485440671724636 < v_* < 1.193485440671724637\n"
        "0.001702981126830401 < min P < 0.001702981126830402\n"
        "-0.123297018873169599 < liminf lambda < -0.123297018873169598\n"
        "limsup lambda = 1/8 by the analytic maximization\n"
        "For the two-mode example, the constant estimates hold up to epsilon=1/256.\n"
        "lambda(2^-36) < -1/16 and lambda(2^-70) > 1/16\n"
        "At epsilon=1/256 the word of length 2^22 has an expanding real multiplier.\n"
        "These comparisons use the formulas and analytic inequalities in Section 3.\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", nargs="?",type=Path)
    args = parser.parse_args()
    result = certificate()
    if args.output:
        args.output.write_text(result,encoding="utf-8")
    print(result,end="")

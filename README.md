# Singular limits of maximal Lyapunov exponents under arbitrary impulsive switching

[![Lean toolchain](https://img.shields.io/badge/dynamic/json?url=https%3A%2F%2Fraw.githubusercontent.com%2Fh-lu%2Fimpulsive-switched-singular-limit-public%2Fmain%2Flean%2Fversion.json&query=%24.lean&label=Lean)](lean/lean-toolchain)
[![Lean CI](https://github.com/h-lu/impulsive-switched-singular-limit-public/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/impulsive-switched-singular-limit-public/actions/workflows/lean.yml)
[![Palomar registration](https://data.palomar-registry.org/badges/PALOMAR-2027-01-01-000138.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000138&version=1)

**Haibo Lu** · Shanghai Institute of Technology · 24 December 2026

[Hexagon preprint (v1)](https://hexagonmath.org/2612.08233v1) · [Zenodo archive](https://doi.org/10.5281/zenodo.25648744) · [Read the paper](paper/paper.pdf) · [TeX](paper/paper.tex) · [Reproduce the computations](paper/examples/README.md) · [Inspect the three Lean statements](lean/Results/Challenge.lean)

## The research question

Singular perturbation theory is a standard way to reduce systems with
widely separated time scales. If the fast subsystem relaxes rapidly,
one expects the reduced slow system to describe the original system's
long-time behavior. This expectation becomes much harder to justify
when the system can switch modes or experience impulses before the fast
transient has decayed.

We study a compact family of linear slow-fast modes, allowing changes
of the slow-fast splitting and state resets at switching marks. In mode
$i$, the dynamics are

$$
\operatorname{diag}(I_{\ell_i},\varepsilon I_{d-\ell_i})P_i\dot X
=\Lambda_i X,
\qquad X(t_k)=R_i X(t_k^-).
$$

The fast blocks are Hurwitz, but no positive minimum dwell time is
imposed. For each fixed $\varepsilon>0$, let

$$
\lambda_\varepsilon=\limsup_{t\to\infty}\frac{1}{t}
\log\sup_\sigma\|\Phi_\sigma^\varepsilon(t)\|.
$$

**Does $\lambda_\varepsilon$ converge as $\varepsilon\downarrow0$?
If it does, what determines its limit? If not, how can we describe
the possible limiting growth rates and decide stability?**

Here $\lambda_\varepsilon$ is the worst asymptotic growth rate over
all admissible switching and impulse signals. Its sign is central to
exponential stability. Convergence matters because a reduced model is
useful for stability analysis only if it captures the relevant behavior
of the original system at small time-scale ratios.

## Why this problem matters

[Haidar, Chitour, Daafouz, Mason and Sigalotti,
*Stability criteria for singularly perturbed impulsive linear switched
systems*, Automatica 194 (2026), 113258](https://arxiv.org/abs/2507.02446v3)
developed lower and upper estimates using two slow reductions.
For fixed minimum dwell time the traditional reduction gives the
singular limit; without that restriction the bounds depend on the
fast dynamics and reset products.

The important unresolved regime motivating this paper is **neutral
fast growth**: the fast exponent measured at switching marks is zero.
Zero exponential growth alone does not imply that all fast transfer
products are bounded. A sequence of fast transients can accumulate,
even when each individual fast block is exponentially stable.
The paper shows that this distinction changes the answer to the
singular-limit problem.

This is therefore not just a question of whether a representative
fast-slow trajectory converges. It concerns the general validity of
model reduction for switched systems over arbitrary long time horizons,
including the possibility that stability and instability alternate at
arbitrarily small values of the perturbation parameter.

## Main results

### 1. Exact oscillatory counterexample (Theorem 1.1)

Two fixed rational modes in dimension 56, with a common equilibrium
structure, a Hurwitz fast block and idempotent resets generating a
finite semigroup, satisfy

$$
\bar\lambda=\widetilde\lambda=-1,
\qquad
\lambda_\varepsilon=-\tfrac18+
P\!\left(\tfrac1{16}\log(1/\varepsilon)\right)
+O\!\left(\varepsilon\log(1/\varepsilon)\right),
$$

where

$$
P(\phi)=\max_{u\ge0}
\left(e^{-u}|\cos(\phi+u/8)|-e^{-2u}\right).
$$

The exact cluster interval is $[\min P-1/8,\,1/8]$, with
$\min P<1/8$. Thus the full system alternates infinitely often
between exponential stability and exponential instability, although
**both slow reductions predict the same strictly negative exponent**.

This is an analytic counterexample, not a numerical observation.
The [phase profile](paper/figures/phase.pdf) and [reproduction
data](paper/examples/README.md) illustrate the mechanism with
reproducible finite calculations.

### 2. The phenomenon persists in simpler switching structures

The oscillatory behavior is not an artifact of changing coordinates
or of switching between two reset maps:

- A single fixed rational mode with a fixed idempotent reset yields the
  same cluster interval when only impulse times vary (Theorem B.1).
  Constant spacings have supremum rate $-1/8$ for sufficiently small
  $\varepsilon$, whereas two appropriately chosen spacings can
  approximate the worst rate.
- Four rational modes with identity resets and continuous trajectories
  produce the same oscillatory profile (Theorem 1.2).

### 3. A convergence theorem and sharp uniformity criterion (Theorem 1.3)

Let $\mathcal S$ be the closure of all finite products of fast
flow-reset maps $R_i e^{sF_i}$, where the fast time $s$ is nonnegative.
If $\mathcal S$ is bounded, the singular limit
$\lambda_* = \lim_{\varepsilon\downarrow0}\lambda_\varepsilon$ exists
and is finite. It satisfies

$$
a\le\bar\lambda\le\widetilde\lambda\le\lambda_*,
$$

where $a$ is the largest spectral abscissa of the individual reduced
slow generators. Both of the last two inequalities can be strict.

More generally, for every $r>\lambda_*$ there is a uniform estimate

$$
\|\Phi^\varepsilon_\sigma(t)\|\le C e^{rt}
$$

for all signals, all $t\ge0$ and all sufficiently small
$\varepsilon$. Conversely, any such uniform estimate at a finite
rate forces boundedness of $\mathcal S$. Product boundedness,
rather than zero fast exponential growth by itself, is therefore
the precise condition for uniform finite-rate control in this setting.

### 4. Characterizing the limit, not merely proving its existence

Theorem 4.3 identifies $\lambda_*$ through a norm variational
characterization incorporating first variations along long fast words.
Slow motion, fast transfers and the first-order drift at norm-contact
directions all enter the characterization. Theorem 4.6 gives a
corresponding Lipschitz-function formulation.

The analysis also yields convergence under bounded fast products on
successive invariant quotients (Theorem 4.7), and identifies the limit
in two important reduction classes (Theorems 5.1 and 5.3).

### 5. Cluster intervals and the limits of algorithmic decidability

When only reset products are bounded, Theorem 6.1 estimates the
physical-time exponent uniformly in $\varepsilon$ by fixed-horizon
trace data and individual spectral abscissae, with error bounded
by a dimension-dependent constant divided by the horizon. Theorem
6.4 and Corollary 6.7 use this to characterize the two endpoints of
the cluster interval and eventual stability, including the zero-rate
boundary.

Theorem 7.4 shows that for rational data of variable dimension,
deciding convergence is undecidable, even when all cluster values
lie in $[-1/2,-1/4]$. This establishes a fundamental computational
limit on general singular reduction, not merely a limitation of a
particular approximation algorithm.

## Reading the paper

A reader interested in the central mathematical contribution should
start with [pages 1–4 of the paper](paper/paper.pdf#page=1), then read
Section 3 for the counterexample and Section 4 for the convergence
criterion. Sections 6–7 develop the general cluster-interval
characterization and undecidability result.

## What is checked in Lean

| Paper | Target | Content |
|---|---|---|
| Theorem 1.1, p. 3 | [Impulsive.theorem_1_1](lean/Results/Challenge.lean#L163) | The rational pair, oscillatory profile and exact cluster interval |
| Theorem 1.3, p. 3 | [Impulsive.theorem_1_3](lean/Results/Challenge.lean#L186) | Convergence, comparisons, both strictness examples, uniform estimates and their converse |
| Theorem 4.3, p. 15 | [Impulsive.theorem_4_3](lean/Results/Challenge.lean#L296) | Contact rates on invariant quotients and the full-space limit |

The [mathematical guide](lean/README.md) describes the hypotheses,
quantifiers and proof organization. One [Comparator file](lean/comparator.json)
selects all three [proved declarations](lean/Results/Solution.lean).
The rest of the paper lies outside this formalization.

## Reproduction

The 48-page reference [PDF](paper/paper.pdf) has SHA-256
`bf049aceee013864fb50cc9bb3e7fa304600af9ea29ccf214c5c622249c391f6`.
With Python 3.11 or newer and GNU Make, the following checks need no
third-party Python packages.

```sh
sha256sum --check SHA256SUMS
make -C paper verify
python3 lean/check.py
```

For the full computation use the [pinned environment](paper/requirements.txt)
and the TeX and Poppler tools in the [paper guide](paper/README.md).
`make -C paper reproduce` rebuilds the examples, runs the tests and
compares the figure and paper byte for byte. The numerical checks
cover specific systems and finite words. The paper gives the
all-signal arguments. See the [source comparison](paper/SOURCE-CHECK.md)
for the relation to earlier work.

For Lean, install elan and follow the [build instructions](lean/README.md).
The version badge reads a file checked against `lean-toolchain`. The
[CI workflow](.github/workflows/lean.yml) runs only on manual dispatch.
Its status covers file integrity, the Lean build and axiom checks.
The separate [Palomar registry record](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000138&version=1) (PALOMAR-2027-01-01-000138, version 1) registers the three selected statements at source commit `5f8b976b6d15ff5cfb9e11027baadc8a57717c06`. The Lean CI badge reports GitHub CI independently.

## Attribution

The [paper](paper/paper.pdf) discloses the use of AI. The [proof guide](lean/README.md)
describes the role of AI in the formalization. The paper, TeX sources,
figures and accompanying manuscript exposition are © 2026 Haibo Lu,
licensed under [CC BY 4.0](licenses/CC-BY-4.0.txt). The code, example
data, formalization and its documentation are distributed under
[Apache-2.0](LICENSE). See [NOTICE](NOTICE) for third-party material.

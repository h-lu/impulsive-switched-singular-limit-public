# Reproducing the examples

All rates in this directory are per unit **physical** time. The [paper](../paper.pdf) proves the statements about the supremum over signals. The files here provide exact input data, checks of algebraic identities, rigorous scalar and matrix enclosures, and numerical illustrations. Each layer has a different scope.

## Starting from the project root

Run the following commands in the environment specified in [requirements.txt](../requirements.txt). The last command also uses pdfLaTeX with PGF/TikZ, latexmk and the Poppler utilities pdftotext, pdffonts and pdfinfo. It starts from an empty directory under `build/`. No source data or reference output is changed.

```sh
make verify
make check
make decisions
make reproduce
```

`make verify` checks the shipped files against the root SHA-256 manifest. `make check` runs the Python tests. `make decisions` generates six physical systems under `build/threshold-examples/` and checks their digests. `make reproduce` regenerates the data, runs tests on the regenerated systems, checks the typesetting and compares every reference output including both PDFs byte for byte. Rendering and floating-point output may vary with software versions. Numerical differences should be examined separately from the exact comparisons.

### Input convention

All three datasets use the equation
\[
 \operatorname{diag}(I_\ell,\varepsilon I_{d-\ell})P\dot X=\Lambda X,\qquad
 X^+=R_iX^- .
\]
Here \(i\) is the outgoing label and \(P=I\). A sparse matrix gives its shape and a list of zero-based triples `[row, column, rational string]`. All absent entries vanish. One unit of fast time is \(\varepsilon\) units of physical time. The fast-time generator is obtained by multiplying the first \(\ell\) rows of \(\Lambda\) by \(\varepsilon\). Multiplication is from right to left.

| Data | Generation and interpretation |
|---|---|
| [oscillator.json](oscillator.json) | [model.py](../checks/model.py) exports the two original modes of (3.4)–(3.6). The order is \(y_1,y_2,w_1,w_2\), each of length 14. The matrix \(\Lambda\) is common. The two entries in `R` are \(R_0,R_1\). The quantity \(z=y+w\) used in the proof is a derived variable. |
| [continuous.json](continuous.json) | [continuous.py](../checks/continuous.py) exports the four original modes of Construction A.1. The labels are \((+,0),(-,0),(+,1),(-,1)\). There are 56 slow and 56 fast real coordinates. Each complex component gives its real part followed by its imaginary part. Each reset is the identity. |
| [timing.json](timing.json) | [timing.py](../checks/timing.py) exports the single mode of Construction B.2 applied to (3.1). The first 62 coordinates are slow. The last 62 are fast. Each group has four blocks of size 14 and three of size two. The list of reset matrices has one entry, an idempotent of rank 14. Every mark applies this same matrix. |

The exact tests reconstruct the equilibrium graphs, reduced generators, reset identities, compression and relevant coordinate changes. In particular, reversing realification requires every \(2\times2\) block to be of the form \(\left(\begin{smallmatrix}a&-b\\b&a\end{smallmatrix}\right)\). A floating-point calculation is never used to certify any of these identities.

### Exact checks without scientific libraries

Run `python3 -B -S checks/exact_data.py` from the project root. This uses only the Python standard library and reads the raw files without importing the generators. It reconstructs [fast-lyapunov.json](fast-lyapunov.json) for the three examples and all six rational decision systems. The file gives multiplicities by flow and a symmetric rational certificate \(H\) for each of the 38 distinct diagonal blocks. The construction uses the strongly connected components of the nonzero pattern of the fast matrix. Ordering the components of this directed graph makes the matrix block triangular. Off-diagonal blocks between components do not affect its spectrum.

For each resulting block \(D\), the script solves and checks entry by entry
\[
 (D+\tfrac14 I)^\top H+H(D+\tfrac14 I)=-I,\qquad H=H^\top>0 .
\]
Successive Schur complements have strictly positive pivots. On a complex eigenvector \(v\) of \(D\) the identity gives \(2(\operatorname{Re}\lambda+1/4)v^*Hv=-v^*v\). Thus all individual fast eigenvalues have real part strictly below \(-1/4\). This test permits different certificates in different modes. It supplies no uniform switched decay estimate.

The same rational check reconstructs the graph \(w=-y\), with the optional scalar free, and applies each \(\Lambda\) to it. The slow generator is \(-I\), with the optional scalar of rate \(-1/2\). Every impulsive reset annihilates the entire graph. The script also checks their multiplication tables and obtains ranks from traces. In the continuous example the slow coordinates are preserved under every frozen fast flow, and both slow jump maps are identities. These checks give the indicated reduced exponents. [Four regression tests](../checks/test_exact_data.py) include negative controls for duplicate entries, corrupted equations and resets, a singular Lyapunov equation, an unstable shifted block and an altered certificate.

## Exponents for all signals

### Two impulsive modes

[certificate.txt](certificate.txt) uses integer ratios throughout. [certify.py](../checks/certify.py) brackets the unique root in Corollary 3.4 by the sign of
\(\sinh(v)\sin(v/8)-\cosh(v)\cos(v/8)/8\).
A geometric majorant bounds the tails of four Taylor expansions. The root and the lower endpoint are enclosed in intervals of width \(10^{-18}\). The sign checks use rational enclosures of \(\pi,\log 2\), the inequalities in §3 and the uniform error estimates in Proposition 3.3.

[rates.txt](rates.txt) bounds the **full maximal exponent** at nine dyadic parameters by Proposition 3.3. To enclose other values, run for example

```sh
python3 checks/oscillator_rate.py --m 8 36 70 --bits 256 --digits 25
```

Here `--m` lists the integers \(m\ge8\) for which \(\varepsilon=2^{-m}\). The upper and lower decimals differ by three units of the requested last place. Increase `--bits` if a comparison is inconclusive. The calculation uses the exponent \(m\) directly, so even the largest parameter exponent in the file has a compact representation.

**Why this gives an upper bound on the supremum.** Write \(\ell=m\log(2)/2,\ t=\varepsilon(\ell+u)\), and
\[
 f_\pm(u)=\pm e^{-u}\cos((\ell+u)/8)-e^{-2u},\qquad
 H(f,t)=\frac{\log(1+tf)}{t}=\int_0^f\frac{dv}{1+tv}.
\]
By (3.3) and §3.3 the exponent plus \(1/8\) is the supremum of the two functions \(H(f_\pm(u),t)\) for \(u\ge0\). For negative \(u\) the admissible values are negative. For \(u\ge16\) each branch is bounded above by \(e^{-16}\), which the code compares with its best certified lower bound.

On \([0,16]\) we have \(0<t<2/25\), with the largest possible upper bound at \(m=8\). On both branches \(|f|\le2,\ |f'|\le4,\ |f''|\le6\). Put \(a=21/25,\ b=2/25,\ c=1/256\). The integral gives
\[
 |H_f|\le1/a,\quad |H_{ff}|\le b/a^2,\quad
 |H_{ft}|\le 2/a^2,\quad |H_{tt}|\le16/(3a^3).
\]
Thus the absolute second derivative of either composite is at most
\(6/a+16b/a^2+16c/a^2+16c^2/(3a^3)<12\).
On an interval of width \(w\), linear interpolation bounds each branch from above by its larger endpoint plus \(12w^2/8\). Taking the larger of the branches preserves the bound even when their graphs cross. [oscillator_rate.py](../checks/oscillator_rate.py) bisects until each cell is below the current lower bound plus a tolerance. All elimination tests use outward enclosures. The script repeats at 192 and 320 bits during reproduction.

**Separate verification of both ends.** [test_rates.py](../checks/test_rates.py) reads the printed decimal bounds as rational numbers. To compare with a proposed rate \(b_0\), set \(c_0=b_0+1/8\) and compare \(f_\pm\) with \(K=(e^{c_0t}-1)/t\). The derivative of \(K\) in \(u\) is \((c_0e^{c_0t}-K)/(\ell+u)\). At 256 bits, a mean value bound on \(f_\pm-K\) using interval derivatives certifies the upper endpoint on all cells. A strictly positive value at a dyadic point certifies the lower endpoint. This check uses neither logarithmic evaluation of the objective nor the curvature bound. Both checks use Arb through python-flint.

### Four continuous modes

[stable-phase.txt](stable-phase.txt) certifies the arithmetic of Corollary A.5, an all-signal upper bound. [stable_phase.py](../checks/stable_phase.py) uses Machin's formula and the positive series for \(2\operatorname{atanh}(1/3)\) to prove that the rounded exponent for \(j=10^{15}\) is \(72517762269235137\). The resulting phase is within \(1/40\) of \((j+1/2)\pi\). The proof in Appendix A supplies the dynamical estimates and gives \(\lambda_\varepsilon\le-1/32\). The very small parameter reflects conservative estimates. This file makes no claim about the first onset of stability.

### One fixed flow and one fixed reset

Theorem B.1(1) gives a supremum of \(-1/8\) over all equally spaced impulse trains for \(0<\varepsilon\le 2^{-48}\). Both the spacing and the number of intervals allowed in a period may depend on \(\varepsilon\). Permitting two distinct spacings in one period recovers the full limiting oscillation. Proposition B.4 proves \(\lambda_{2^{-109}}<-1/16\) for unrestricted signals, as well as the positive lower bound below. [test_timing.py](../checks/test_timing.py) verifies the rational coefficients, projection, generator, equilibrium graph, norm constants, the two perturbation budgets for equal spacings, and the inequalities for both parameter values. The nine two-mode rates in [rates.txt](rates.txt) do not apply to this different realization.

## Finite periodic witnesses

[finite-words.txt](finite-words.txt) contains certified lower bounds from actual locally finite signals. [interval_periods.py](../checks/interval_periods.py) starts with rational entries from the physical matrices and uses complex balls at 512 and 720 bits. Powers are evaluated by repeated squaring. Repetition of the indicated word is admissible at each fixed parameter.

* At \(\varepsilon=2^{-8}\), let \(s=5\log2,\ n=2^{22}\). Use \(n\) dwells of fast length \(s/n\), first \(n-1\) with label 0 and last with label 1. If \(E\) is the dwell flow, the product is \(Y=R_1(R_0E)^n\) since \(R_1R_0=R_1\). It has rank at most two. The quadratic factor of the characteristic polynomial has coefficients \(1,-\operatorname{tr}Y,((\operatorname{tr}Y)^2-\operatorname{tr}(Y^2))/2\). Its value at 1 is negative and the trace is positive. The larger root gives a word rate between 0.0784 and 0.0785. The larger optimal rate in [rates.txt](rates.txt) is consistent with this lower bound.
* At \(\varepsilon=2^{-70}\) use the four continuous modes. Spend 25 fast units at kind 0, then 3 at kind 1. In each part alternate \(+,-\) for \(2^{52}\) pairs of equal dwells. This gives \(2^{54}\) positive intervals in a period of physical length \(\tau=28\,2^{-70}\). Let \(Y\) be the complex representation of its product. Put \(z_c=e^{28\mathrm i+0.08\tau}\), \(R=0.02\tau\), and \(d(z)=\det(zI-(Y-z_c I))=\sum d_j z^j\). The calculations show \(|d_1|R>1.80\times10^{-33}\) and \(\sum_{j\ne1}|d_j|R^j<3.1\times10^{-34}\). Rouché's theorem gives an eigenvalue in the disk of radius \(R\) about \(z_c\). The checked bound \(\log(|z_c|-R)/\tau>0.059\) proves instability for the original real system.

[timing-period.txt](timing-period.txt) gives an independent test of the finite single-mode word in Proposition B.4. [timing_period.py](../checks/timing_period.py) factors the physical reset as \(R=JL\) by selecting a nonsingular pivot block and verifies \(LJ=I_{14}\) with exact rationals. Here \(J,L\) are coordinates for the physical reset image. Write \(B\) for the full 124-dimensional fast-time generator. With \(\varepsilon=2^{-70}\), let
\[
 A=L e^{sB/n} J,\quad C=L e^{\tau B}J,\quad
 s=36\log 2,\quad n=2^{140},\quad \tau=\log3 .
\]
The code evaluates both full matrix exponentials. For each spacing alone the computed ball upper bounds give \(\|A^{2^{210}}\|_\infty<1/10\) and \(\|C^{2^{72}}\|_\infty<1/10\). For the mixed word it verifies
\[
 \det(zI_{14}-CA^n)<0,\qquad z=e^{0.07\varepsilon(s+\tau)} .
\]
Since the polynomial is real and monic, there is a real multiplier larger than \(z\). This is a single finite word with \(n+1\) positive intervals. The computation uses repeated squaring at 512 and 720 bits. The all-spacing statement in the theorem has its own proof.

## Illustrations and regression tests

[periods.csv](periods.csv) records high-precision calculations by [period.py](../checks/period.py). The 70- and 90-decimal-digit runs agree at the printed precision. The first row is the impulsive word above. The last two rows concern the first tensor block after **averaging the signs** in the continuous model. For a given row set \(s=\ell+u\) with \(u\) from the third column, then \(v=\log\ell\). The product first uses kind 0 for \(s\), then kind 1 for \(v\), in fast time. Its negative rate at \(2^{-36}\) concerns only that block and that period. It does not prove exponential stability under arbitrary switching.

[phase.csv](phase.csv) and the [figure](../figures/phase.pdf) are produced by [profile.py](../checks/profile.py). The columns give \(\phi/\pi\), a maximizing mesh location and the sampled value of \(P(\phi)-1/8\). There are 8193 phases and the mesh spacing for \(u\) is \(1/500\) up to 16. In exact arithmetic the maximization error is bounded by
\(\max(e^{-16},(5+1/64)/(8\cdot500^2))=2.5078125\times10^{-6}\).
Apply the interpolation estimate to each signed branch before taking their maximum. The additional error of linear interpolation in phase is at most \(\pi/(2\cdot8192)\) by Lipschitz continuity. The code compares 149 phases against a finer and longer mesh. The analytic extrema in the paper do not depend on the plot.

[Figure 2](../figures/window.tex) is a vector schematic typeset by TikZ. It distinguishes the two window cuts in Lemma 4.5 from the reset times. Its positions encode order and contain no numerical evidence.

[grid.py](../checks/grid.py) is a reference enumeration for small choices of \(T,N,k\) in (6.8). It preserves possible initial, intermediate and final reset strings. It enforces an outgoing reset on every label change. The regression test compares two enumerations with 364 distinct numerical products in a three-cell fixture. The theorem's general bound on \(N\) is far too large for ordinary exhaustive enumeration.

[Additional checks](../checks/test_limiting_regimes.py) cover the change of coordinates for a word with two different slow dimensions, observation before or after a reset, the shrinking physical duration in §4, the cuts in Lemma 4.5, physical normalization in (6.11) and the modulus of the complex weights in §A.4. The window and grid checks are finite floating-point tests. The others use exact symbolic computations. Run `make critical` for these six checks alone.

## Rational input transformations

[rational-pair.json](rational-pair.json) is the small input for [decision.py](../checks/decision.py). Each of the matrices squares to zero. Their alternating product has spectral radius \(3/2\), hence the joint spectral radius is \(\sqrt{3/2}\). The three systems generated for Theorem 7.4 have respective dimensions 1345, 120 and 232. The exact selector coefficients, the input scale \(1/240\) and all file hashes are in [decision-digests.json](decision-digests.json). [timing-digests.json](timing-digests.json) gives the corresponding single-mode systems in Theorem B.1(2), of dimensions 2737, 252 and 476. The extra scalar in the first system is placed just after the slow vector \(y\). The six ready-to-read JSON files are in [threshold-examples](threshold-examples/). Their names end in the part number of Theorem 7.4. For a different pair of distinct equal-size square matrices, supply integers or quoted rational strings.

| Promise | Two modes | One mode |
|---|---|---|
| Strictly negative cluster interval | [Part 1](threshold-examples/theorem-7-4-part-1.json) | [Part 1](threshold-examples/theorem-B-1-decision-1.json) |
| Equality with the traditional exponent | [Part 2](threshold-examples/theorem-7-4-part-2.json) | [Part 2](threshold-examples/theorem-B-1-decision-2.json) |
| Strict signs at a zero limit | [Part 3](threshold-examples/theorem-7-4-part-3.json) | [Part 3](threshold-examples/theorem-B-1-decision-3.json) |

For this specific pair, the joint spectral radius exceeds one. In both columns the first system has at least two different negative cluster values, the second has a limit strictly greater than \(-1\), and the third has a zero limit approached through strictly positive values for all sufficiently small parameters. These conclusions follow analytically from the respective reductions.

```sh
mkdir -p build
python3 checks/decision.py examples/rational-pair.json build/decision-digests.json --systems build/threshold-examples
python3 checks/timing.py build/timing-digests.json --pair examples/rational-pair.json --systems build/threshold-examples
```

The equality construction permits a zero observation block. In (7.10) the coefficient for \(a=j=0\) is zero because \(p_0(0)=p_1(0)=0\). The generator here omits this summand, so for the supplied pair the auxiliary dimension is \(k=30\) and the single-mode physical dimension is \(2(4k+3\cdot2)=252\). Retaining the zero summand instead gives \(k=32\), hence dimension 268. The extra term vanishes in the auxiliary compression, and both constructions satisfy the same estimates. Their raw physical matrices have different sizes.

These programs construct the rational matrices used in the reductions. They do not determine a joint spectral radius, decide a universal stability predicate or approximate the general cluster interval by a finite sweep.

# Singular limits of maximal Lyapunov exponents under arbitrary impulsive switching

This Lean 4 project proves three statements from Haibo Lu's 48-page
manuscript of 24 December 2026. The reference PDF has SHA-256
`bf049aceee013864fb50cc9bb3e7fa304600af9ea29ccf214c5c622249c391f6`.
The [paper and reproduction files](https://github.com/h-lu/impulsive-switched-singular-limit-public/tree/main/paper)
are maintained separately from this proof snapshot.

| Paper | Declaration in `Impulsive` | Proof components |
|---|---|---|
| 1.1, p. 3, (1.6) | [theorem_1_1](Results/Challenge.lean#L163) | [Profile](Oscillation11/Profile.lean), [auxiliary estimates](Oscillation11/Auxiliary.lean), [realization](Oscillation11/Realization.lean) |
| 1.3, p. 3, (1.8) | [theorem_1_3](Results/Challenge.lean#L186) | [Comparison](Bounded13/Comparison.lean), [strict inequalities](Bounded13/Examples.lean) |
| 4.3, p. 15, (4.6) | [theorem_4_3](Results/Challenge.lean#L296) | [Algebra](Contact43/Algebra.lean), [expansion](Contact43/Expansion.lean), [upper bound](Contact43/Upper.lean), [lower bound and conclusion](Contact43/Sliding.lean) |

The earlier 46-page version located Theorem 4.3 on p. 14. That pagination
survives in source comments. The theorem numbers, displayed statements
and Definitions 4.1–4.2 agree in the two versions. Coverage is limited to
these three targets. In particular this project makes no certification
claim for Theorem 1.2, the remaining results on traces and decision
problems, or the appendices. No priority claim is made.

## What the statements mean

**Dynamics.** Fix $d\ge 2$ and a nonempty compact family of modes
$i=(\ell_i,P_i,\Lambda_i,R_i)$ of real matrices with $1\le\ell_i<d$
and $P_i$ invertible. The dimension coordinate is discrete. Split
$\Lambda_i P_i^{-1}$ into blocks $A_i,B_i,C_i,D_i$ at row and column
$\ell_i$. Every eigenvalue of $D_i$ has strictly negative real part.
Let $E_s,E_f$ select the first and remaining rows in this mode. In
physical coordinates put
$F_i=P_i^{-1}E_f^\top E_f\Lambda_i$ and
$G_i=P_i^{-1}E_s^\top E_s\Lambda_i$.
At fixed $\varepsilon>0$ a completed dwell of length $t>0$ applies
$R_i\exp(t(F_i/\varepsilon+G_i))$. A mark resets using the outgoing
label, even when the next label is the same. There is no positive
minimum dwell. Products act with the latest factor on the left.

Every finite observation consists of such a word, possibly empty,
followed by a flow of length $u\ge0$ without a final reset. At a mark take
$u=0$ and include the reset. Local finiteness gives this representation.
Conversely, continuing the last mode forever realizes every such
observation. At each fixed time take the supremum of the Euclidean
operator norms over all observations. The limsup of its logarithm
divided by time is $\lambda_\varepsilon$. The extended reals retain
infinite values, including $\log 0=-\infty$.

**Reductions.** Write $q_i=E_sP_i$,
$J_i=P_i^{-1}(E_s^\top-E_f^\top D_i^{-1}C_i)$,
$\Pi_i=J_i q_i$ and $M_i=A_i-B_iD_i^{-1}C_i$.
The number $a$ is the maximum slow spectral abscissa. Lean takes the
supremum over modes and complex eigenvalues. Its finiteness and
attainment follow in [SingleDwell](Impulsive/SingleDwell.lean) from
`slowMax_eq_coe_and_attained`. Let $\mathcal R$ and $\mathcal S$ be
the closures of all products, including the identity, of resets and
of $U_i(s)=R_i\exp(sF_i)$, $s\ge0$, respectively. The two reduced
systems flow with $M_i$ and jump from $i$ to $j$ by $q_j W R_i J_i$.
Use $W=I$ for $\bar\lambda$ and a fresh $W\in\mathcal S$ at every
mark for $\widetilde\lambda$. The rectangular maps include the last
slow flow and allow different initial and final dimensions.

**Theorem 1.1.** Two distinct rational modes can have $d=56$,
$\ell_i=28$, $P_i=I$, a common $\Lambda$, idempotent resets generating
a finite semigroup, and $R_i\Pi_i=0$. For the same pair both reduced
rates are $-1$. Define

$$
P(\phi)=\max_{u\ge0}\left(e^{-u}|\cos(\phi+u/8)|-e^{-2u}\right).
$$

The maximum exists at every phase. For some $c>0$ and $0<\delta<1$,
every $0<\varepsilon<\delta$ has finite exponent and

$$
\left|\lambda_\varepsilon+\tfrac18-P(\log(1/\varepsilon)/16)\right|
\le c\varepsilon\log(1/\varepsilon).
$$

The minimum $m$ of $P$ exists and is less than $1/8$. The entire
cluster set at $0^+$ is $[m-1/8,1/8]$, including both signs.

**Theorem 1.3.** Whenever $\mathcal S$ is bounded, the exponent
converges at $0^+$ to a real $l$ with
$a\le\bar\lambda\le\widetilde\lambda\le l$. Each $r>l$ admits positive
$C,\delta$ bounding every observation by $C e^{rt}$ for all $t\ge0$
and $0<\varepsilon<\delta$. Conversely, such an estimate for any one
real $r$ implies boundedness of $\mathcal S$, without assuming convergence.
Two separate existential claims give $\bar\lambda<\widetilde\lambda$
and $\widetilde\lambda<l$, respectively, under the same model and
boundedness conditions. Examples 5.4 and 5.2 supply different witnesses.
The formal result requires strictness, without prescribing the optimized
rates of those examples.

**Theorem 4.3.** Assume $\mathcal R$ is bounded. Use the unital real
algebra generated by all $R_i Z_1\cdots Z_k$ with $k\ge0$ and each
$Z_j\in\{F_i,G_i\}$ for that same mode. Let $V=Y/Z$ be a nonzero
quotient of invariant subspaces $Z\subsetneq Y$. Both subspaces are
invariant under the algebra. Individual unfinished flows need not
preserve either. Superscript $V$ denotes the induced map on every
equivalence class. Bound the closure of all completed fast products on
$V$, including the identity. No such full-space bound is assumed here.

For any word of positive fast dwell times, $Y_w(z)$ uses generators
$F_i+zG_i$ and the same outgoing resets. Put $S=|w|$ equal to total
fast time. Take all joint limits $(U,D)$ of
$(Y_w(0)^V,(Y_w'(0))^V/S)$ along words with $S\to\infty$. Differentiate
the complete product before passing to the quotient. Let $b(V)$ be the
infimum of real $b\ge a$ for which one norm $N$ on $V$ satisfies

* $\|U_i(s)^V\|_N\le1$ and $\|(R_i J_i\exp(tM_i)q_i)^V\|_N\le e^{bt}$
  for every mode and all $s,t\ge0$,
* $p(Dx)\le b$ for every joint limit and every vector and real covector
  satisfying $N(x)=N^*(p)=p(Ux)=1$. Here $N^*$ is the dual norm.

Then $a\le b(V)<\infty$ and $b(V)\le\liminf_{\varepsilon\downarrow0}
\lambda_\varepsilon$ for the full physical system. Each $r>b(V)$ admits
positive $C,\delta$ such that $\|Y_w(\varepsilon)^V\|\le C e^{r\varepsilon S}$
in the Euclidean quotient norm for all completed words and all
$0<\varepsilon<\delta$. In particular, boundedness of the full
$\mathcal S$ implies equality of the lower and upper physical limits
with $b(\mathbb R^d)$. The whole space is represented by the top
subspace modulo zero.

## Build and check

With elan on Linux, run these commands at the Lean project root using
Python 3.11 or newer. The first build needs the pinned packages.
The last command requires a working bubblewrap sandbox with user namespaces.

```sh
export LEAN_NUM_THREADS=1
python3 check.py
lake exe cache get
lake build Results.Challenge Results.Solution
python3 check.py --axioms
lake comparator --config comparator.json
```

[One configuration](comparator.json) selects all three declarations.
[Challenge](Results/Challenge.lean) imports only Mathlib directly.
Its three deliberate holes mark the statements to compare.
[Solution](Results/Solution.lean) imports the proofs and
[their definitions](Results/ExactDefs.lean) independently. The
only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
`check.py` tests the original statement digests and signatures. It also
checks that removing the three theorem blocks leaves exactly the
proof-side definitions. For the bounds in `fastRows` and `whole`, direct
natural-number proof terms avoid private names that depend on the
module path. The two witnesses agree with the original tactic proofs
by proof irrelevance. No declaration is inserted by a metaprogram.

The analysis in `ImpulsiveProof` uses its own definitions. The final
proofs transport the reduced transitions in both directions by induction
and identify the quotient representations directly. The three proofs
are complete at source level. Build, axiom inspection, comparison,
independent kernel replay and registry review are distinct checks.
There is no claim of official verification or registration here.

## Provenance and license

The model and comparison problem follow Haidar, Chitour, Daafouz,
Mason and Sigalotti [§§1–3](https://arxiv.org/abs/2507.02446v3).
The submitted mathematics is drawn from the paper above. The
[earlier formalization](https://github.com/h-lu/structurally-aligned-switched-dae-lean/tree/61b6e661764bf97cf977b8785dfcfecac1ee7b5f)
provided reusable rate, spectral and matrix-product arguments.
The DAE assumptions and its main theorems are separate from this model.

AI agents contributed to the Lean transcription, proofs, packaging and
statement comparison. A machine-assisted source review checked the
translation against the revised paper. No human review of every Lean
proof is claimed. The paper contains its own AI disclosure.
This proof project is distributed under [Apache-2.0](LICENSE).
See [NOTICE](NOTICE) and the [preserved license](DAE/LICENSE).

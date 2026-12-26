module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Data.EReal.Inv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The impulsive model (1.1)–(1.5)
Haibo Lu, *Singular limits of maximal Lyapunov exponents under arbitrary impulsive switching*.
All matrix norms, including rectangular ones, are Euclidean operator norms.
The rate convention adapts SwitchedDAE (Palomar 000283 v1, Apache-2.0).
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal
namespace Impulsive

section
/-- Real matrices from dimension n to dimension m. -/
abbrev Rect (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
/-- Endomorphisms of the physical or a coordinate space. -/
abbrev Mat (n : ℕ) := Rect n n
/-- A mode (ℓ,P,Λ,R) with product topology. The dimension coordinate is discrete. -/
abbrev Mode (d : ℕ) := Fin (d+1) × Mat d × Mat d × Mat d

variable {d : ℕ} (i : Mode d)
/-- Number of slow coordinates. -/
abbrev ell := i.1.val
/-- Change of coordinates. -/
abbrev P := i.2.1
/-- Right hand side of (1.1). -/
abbrev Λ := i.2.2.1
/-- Reset of the outgoing interval, including repeated labels. -/
abbrev R := i.2.2.2
/-- Row selector for the first ℓ coordinates. -/
def slowRows : Rect (ell i) d :=
  (1 : Mat d).submatrix (Fin.castLE (Nat.le_of_lt_succ i.1.isLt)) id
/-- Row selector for coordinates ℓ through d−1, numbered from zero. -/
def fastRows : Rect (d - ell i) d :=
  (1 : Mat d).submatrix (fun j : Fin (d - ell i) => ⟨ell i + j.val, Nat.add_lt_of_lt_sub' j.isLt⟩) id
/-- Slow-slow block of ΛP⁻¹. -/
def A := slowRows i * (Λ i * (P i)⁻¹) * (slowRows i).transpose
/-- Slow-fast block of ΛP⁻¹. -/
def B := slowRows i * (Λ i * (P i)⁻¹) * (fastRows i).transpose
/-- Fast-slow block of ΛP⁻¹. -/
def C := fastRows i * (Λ i * (P i)⁻¹) * (slowRows i).transpose
/-- Fast-fast block of ΛP⁻¹. -/
def D := fastRows i * (Λ i * (P i)⁻¹) * (fastRows i).transpose
/-- Fast part in the original coordinates, cancelling PP⁻¹ in (1.3). -/
def F := (P i)⁻¹ * (fastRows i).transpose * fastRows i * Λ i
/-- Slow part in the original coordinates. -/
def G := (P i)⁻¹ * (slowRows i).transpose * slowRows i * Λ i
/-- Slow coordinates in mode i. -/
def q := slowRows i * P i
/-- Equilibrium graph over the slow coordinates. -/
def J := (P i)⁻¹ * ((slowRows i).transpose - (fastRows i).transpose * (D i)⁻¹ * C i)
/-- Equilibrium projection. -/
def proj := J i * q i
/-- Reduced generator. -/
def M := A i - B i * (D i)⁻¹ * C i
/-- Completed fast letter, also used at zero dwell in the closed semigroup. -/
def U (s : ℝ) := R i * NormedSpace.exp (s • F i)
/-- Complex spectrum of a real square matrix. -/
def eigenvalues {n : ℕ} (X : Mat n) := spectrum ℂ (X.map Complex.ofReal)

variable (K : Set (Mode d))
/-- Standing assumptions of §1.1. The slow dimension may vary over K. -/
def Model : Prop :=
  2 ≤ d ∧ K.Nonempty ∧ IsCompact K ∧
  ∀ i ∈ K, 1 ≤ ell i ∧ ell i < d ∧ (P i).det ≠ 0 ∧
    ∀ z ∈ eigenvalues (D i), z.re < 0

/-- The largest slow spectral abscissa a, written as an extended supremum. -/
def slowMax : EReal :=
  ⨆ i : K, ⨆ z : eigenvalues (M i.val), (z.val.re : EReal)
/-- Products of letters, including the identity, then topological closure. -/
def closedProducts (T : Set (Mat d)) : Set (Mat d) :=
  closure (Submonoid.closure T : Set (Mat d))
/-- The closed fast semigroup 𝒮. -/
def fastSet := closedProducts {X | ∃ i ∈ K, ∃ s : ℝ, 0 ≤ s ∧ X = U i s}
/-- One common bound, including for the empty product. -/
def Bounded {E : Type} [Norm E] (T : Set E) : Prop := ∃ c : ℝ, ∀ X ∈ T, ‖X‖ ≤ c

/-- Completed intervals in chronological order, with no minimum positive length. -/
abbrev Word := List (K × Set.Ioi (0 : ℝ))
variable {K}
/-- Sum of the dwells in the clock of the word. -/
def duration (w : Word K) : ℝ := (w.map fun a => a.2.val).sum
/-- Completed transfer for the specified generator, last reset on the left. -/
def product (H : Mode d → Mat d) (w : Word K) : Mat d :=
  (w.reverse.map fun a => R a.1.val * NormedSpace.exp (a.2.val • H a.1.val)).prod
/-- The physical generator with ε fixed for the entire signal. -/
def physical (ε : ℝ) (j : Mode d) := ε⁻¹ • F j + G j

variable (K)
/-- Observations at time t. A zero tail observes the last reset itself.
A positive tail observes a flow with no terminal reset. -/
def Observed (ε t : ℝ) (X : Mat d) : Prop :=
  ∃ w : Word K, ∃ j ∈ K, ∃ u : ℝ, 0 ≤ u ∧ duration w + u = t ∧
    X = NormedSpace.exp (u • physical ε j) * product (physical ε) w
/-- Supremum over all signals at fixed ε and t, possibly infinite. -/
def worst (ε t : ℝ) : ℝ≥0∞ :=
  ⨆ X : Mat d, ⨆ _ : Observed K ε t X, ENNReal.ofReal ‖X‖
/-- Equation (1.2), taking the log of the supremum, with log 0 = −∞. -/
def growth (f : ℝ → ℝ≥0∞) : EReal := limsup (fun t : ℝ => (f t).log / (t : EReal)) atTop
/-- Physical maximal Lyapunov exponent λ_ε. -/
def exponent (ε : ℝ) := growth (worst K ε)
end

section
variable {d : ℕ} (K : Set (Mode d))

/-- The reduced transition from initial mode i to current mode j just
after a mark (or initially). A fresh W is chosen at each step. -/
inductive Reduced (T : Set (Mat d)) (i : K) :
    (j : K) → ℝ → Rect (ell j.val) (ell i.val) → Prop where
  | start : Reduced T i i 0 1
  | mark {j : K} {t : ℝ} {X : Rect (ell j.val) (ell i.val)}
      (prev : Reduced T i j t X) (k : K) (s : ℝ) (hs : 0 < s) (W : Mat d) (hW : W ∈ T) :
      Reduced T i k (t + s)
        (q k.val * W * R j.val * J j.val * NormedSpace.exp (s • M j.val) * X)

/-- Include the last unreset slow flow, possibly of length zero, before
taking the worst norm over all initial and terminal dimensions. -/
def slowWorst (T : Set (Mat d)) (t : ℝ) : ℝ≥0∞ :=
  ⨆ i : K, ⨆ j : K, ⨆ X : Rect (ell j.val) (ell i.val),
    ⨆ v : ℝ, ⨆ _ : Reduced K T i j v X, ⨆ _ : v ≤ t,
      ENNReal.ofReal ‖NormedSpace.exp ((t - v) • M j.val) * X‖
/-- Traditional exponent, jump qⱼRᵢJᵢ. -/
def bar := growth (slowWorst K {1})
/-- Augmented exponent, jump qⱼWRᵢJᵢ with W in 𝒮. -/
def tilde := growth (slowWorst K (fastSet K))
end

section
/-- Entrywise rationality in the displayed physical basis. -/
def RationalEntries {n : ℕ} (X : Mat n) : Prop :=
  ∀ j k, ∃ c : ℚ, X j k = (c : ℝ)
/-- Values maximized in (1.6), including u = 0. -/
def profileValues (φ : ℝ) : Set ℝ :=
  (fun u : ℝ => Real.exp (-u) * |Real.cos (φ + u / 8)| - Real.exp (-2 * u)) '' Set.Ici 0
/-- The profile P. Attainment for every phase is part of the statement. -/
def profile (φ : ℝ) := sSup (profileValues φ)
/-- The error bound in (1.6), requiring a finite exponent on the whole punctured interval. -/
def ProfileEstimate (K : Set (Mode 56)) : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
    ∃ l : ℝ, exponent K ε = (l : EReal) ∧
      |l - (-1 / 8 + profile (Real.log (1 / ε) / 16))| ≤ c * ε * Real.log (1 / ε)
/-- All cluster values as ε approaches zero from above, including any infinite ones. -/
def clusters {d : ℕ} (K : Set (Mode d)) : Set EReal :=
  {v | MapClusterPt v (𝓝[>] 0) (exponent K)}

/-- Theorem 1.1, p. 3. One rational pair realizes both reduced exponents,
the oscillatory asymptotic formula and exactly the stated cluster interval. -/
theorem theorem_1_1 :
  ∃ i j : Mode 56, i ≠ j ∧ Λ i = Λ j ∧
    let K : Set (Mode 56) := {i, j}
    Model K ∧
    (∀ k ∈ K, ell k = 28 ∧ P k = 1 ∧ RationalEntries (P k) ∧
      RationalEntries (Λ k) ∧ RationalEntries (R k) ∧
      R k * R k = R k ∧ R k * proj k = 0) ∧
    (Submonoid.closure (R '' K) : Set (Mat 56)).Finite ∧
    bar K = -1 ∧ tilde K = -1 ∧
    (∀ φ, IsGreatest (profileValues φ) (profile φ)) ∧ ProfileEstimate K ∧
    ∃ m : ℝ, IsLeast (Set.range profile) m ∧ m < 1 / 8 ∧
      clusters K = Set.Icc ((m - 1 / 8 : ℝ) : EReal) ((1 / 8 : ℝ) : EReal) := by sorry
end

section
/-- A single prefactor and cutoff work at the fixed real rate r, simultaneously
for all small positive ε, all horizons (including zero) and all signals. -/
def UniformBound {d : ℕ} (K : Set (Mode d)) (r : ℝ) : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
    ∀ t : ℝ, 0 ≤ t → ∀ X : Mat d, Observed K ε t X → ‖X‖ ≤ c * Real.exp (r * t)

/-- Theorem 1.3, p. 3. The converse needs no boundedness hypothesis.
The last two comparisons can be strict in two possibly different systems. -/
theorem theorem_1_3 :
  (∀ (d : ℕ) (K : Set (Mode d)), Model K →
    (Bounded (fastSet K) →
      ∃ l : ℝ, Tendsto (exponent K) (𝓝[>] 0) (𝓝 (l : EReal)) ∧
        slowMax K ≤ bar K ∧ bar K ≤ tilde K ∧ tilde K ≤ (l : EReal) ∧
        ∀ r : ℝ, l < r → UniformBound K r) ∧
    (∀ r : ℝ, UniformBound K r → Bounded (fastSet K))) ∧
  (∃ (d : ℕ) (K : Set (Mode d)), Model K ∧ Bounded (fastSet K) ∧ bar K < tilde K) ∧
  (∃ (d : ℕ) (K : Set (Mode d)) (l : ℝ), Model K ∧ Bounded (fastSet K) ∧
    Tendsto (exponent K) (𝓝[>] 0) (𝓝 (l : EReal)) ∧ tilde K < (l : EReal)) := by sorry
end

section
variable {d : ℕ} (K : Set (Mode d))

/-- The reset semigroup ℛ, closed and containing I. -/
def resets := closedProducts (R '' K)
/-- Slow transfer Lᵢ(t) including the outgoing reset (1.5). -/
def L (i : Mode d) (t : ℝ) := R i * J i * NormedSpace.exp (t • M i) * q i
/-- The unital real algebra ℬ in (4.2), with just one mode per generator.
The empty list gives Rᵢ. Arbitrary sums and products may mix generators. -/
def transferAlgebra : Subalgebra ℝ (Mat d) :=
  Algebra.adjoin ℝ {X | ∃ i ∈ K, ∃ zs : List (Mat d),
    (∀ Z ∈ zs, Z = F i ∨ Z = G i) ∧ X = R i * zs.prod}

/-- Euclidean state space with column vectors. -/
abbrev State (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- Action of a real matrix on Euclidean column vectors. -/
def act (X : Mat d) : State d →ₗ[ℝ] State d :=
  Matrix.toEuclideanLin (𝕜 := ℝ) (n := Fin d) (m := Fin d) X
/-- Numerator Y and denominator Z of a nonzero real quotient. -/
structure Factor (n : ℕ) where
  Y : Submodule ℝ (State n)
  Z : Submodule ℝ (State n)
  proper : Z < Y

namespace Factor
variable (V : Factor d)
/-- Simultaneous invariance under ℬ. Uncompleted flows need not preserve the subspaces. -/
def Invariant : Prop :=
  ∀ X ∈ transferAlgebra K, ∀ x : State d,
    (x ∈ V.Y → act X x ∈ V.Y) ∧
    (x ∈ V.Z → act X x ∈ V.Z)
/-- Z as a subspace of Y. -/
def lower := V.Z.comap V.Y.subtype
/-- The quotient is normed since the denominator is closed. -/
instance closedLower : IsClosed (V.lower : Set V.Y) :=
  V.lower.isClosed_of_finiteDimensional
/-- The actual space Y/Z, with the Euclidean quotient norm. -/
abbrev Space := V.Y ⧸ V.lower
/-- Operators on Y/Z, with its induced operator norm. -/
abbrev Op := V.Space →L[ℝ] V.Space
/-- T is the operator induced by X, tested on every representative.
The image must belong to Y and its class must equal T applied to the input class. -/
def Induces (X : Mat d) (T : V.Op) : Prop :=
  ∀ y : V.Y, ∃ z : V.Y, z.val = act X y.val ∧
    V.lower.mkQ z = T (V.lower.mkQ y)
end Factor

/-- The whole space as the quotient of the top subspace by zero. -/
def whole (hd : 2 ≤ d) : Factor d :=
  haveI : NeZero d := ⟨Nat.ne_zero_of_lt (show 1 < d from hd)⟩
  ⟨⊤, ⊥, bot_lt_top⟩

variable {K}
/-- Completed fast-clock transfer Y_w(z) in (4.1), as a function of the parameter. -/
def Yword (w : Word K) (z : ℝ) := product (fun i => F i + z • G i) w
/-- Derivative W_w of the whole transfer, before passing to the quotient. -/
def variation (w : Word K) := deriv (Yword w) 0

variable (K) (V : Factor d)
/-- 𝒮_V in Definition 4.1, including the empty word. -/
def quotientFast : Set V.Op :=
  closure {T | ∃ w : Word K, V.Induces (Yword w 0) T}
/-- All joint limits in (4.3), using the same word and the same fast duration
in both coordinates. The number of letters is unrestricted. -/
def driftPairs : Set (V.Op × V.Op) :=
  {p | ∃ (w : ℕ → Word K) (u v : ℕ → V.Op),
    (∀ n, 0 < duration (w n) ∧ V.Induces (Yword (w n) 0) (u n) ∧
      V.Induces (variation (w n)) (v n)) ∧
    Tendsto (fun n => duration (w n)) atTop atTop ∧
    Tendsto (fun n => (u n, (duration (w n))⁻¹ • v n)) atTop (𝓝 p)}

/-- Arbitrary real norm on the quotient, independent of the background Euclidean norm. -/
def IsNormOn (N : V.Space → ℝ) : Prop :=
  N 0 = 0 ∧ (∀ x, x ≠ 0 → 0 < N x) ∧ (∀ x y, N (x + y) ≤ N x + N y) ∧
    ∀ (c : ℝ) x, N (c • x) = |c| * N x
/-- Unit dual norm, by maximization over the closed N-unit ball. -/
def UnitDual (N : V.Space → ℝ) (p : V.Space →ₗ[ℝ] ℝ) : Prop :=
  IsGreatest {r : ℝ | ∃ y, N y ≤ 1 ∧ r = |p y|} 1
/-- Definition 4.2. One norm works for all the letters in (4.4) and
all contact directions in (4.5). Support is tested at Ux. -/
def Admissible (b : ℝ) : Prop :=
  slowMax K ≤ (b : EReal) ∧ ∃ N : V.Space → ℝ, IsNormOn V N ∧
    (∀ i ∈ K, ∀ s : ℝ, 0 ≤ s → ∃ T : V.Op, V.Induces (U i s) T ∧
      ∀ x, N (T x) ≤ N x) ∧
    (∀ i ∈ K, ∀ t : ℝ, 0 ≤ t → ∃ T : V.Op, V.Induces (L i t) T ∧
      ∀ x, N (T x) ≤ Real.exp (b * t) * N x) ∧
    ∀ pair ∈ driftPairs K V, ∀ (x : V.Space) (p : V.Space →ₗ[ℝ] ℝ),
      N x = 1 → UnitDual V N p → p (pair.1 x) = 1 → p (pair.2 x) ≤ b
/-- b(V) is the extended infimum over real admissible rates. An empty set gives +∞. -/
def contactRate : EReal := ⨅ b : ℝ, ⨅ _ : Admissible K V b, (b : EReal)
/-- Lower physical limit λ₋ of (1.2). -/
def lowerLimit := liminf (exponent K) (𝓝[>] 0)
/-- Upper physical limit λ₊ of (1.2). -/
def upperLimit := limsup (exponent K) (𝓝[>] 0)

/-- Theorem 4.3, p. 14. Equation (4.6) holds for every completed word
on every qualifying quotient. The comparison from below uses the full physical
exponent. Equality of the limits only requires bounded fast products on the full space. -/
theorem theorem_4_3 :
  ∀ (d : ℕ) (K : Set (Mode d)) (h : Model K), Bounded (resets K) →
    (∀ V : Factor d, Factor.Invariant K V → Bounded (quotientFast K V) →
      slowMax K ≤ contactRate K V ∧ contactRate K V < ⊤ ∧
      contactRate K V ≤ lowerLimit K ∧
      ∀ r : ℝ, contactRate K V < (r : EReal) →
        ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
          ∀ w : Word K, ∃ T : V.Op, V.Induces (Yword w ε) T ∧
            ‖T‖ ≤ c * Real.exp (r * ε * duration w)) ∧
    (Bounded (fastSet K) →
      lowerLimit K = upperLimit K ∧ upperLimit K = contactRate K (whole h.1)) := by sorry
end

end Impulsive

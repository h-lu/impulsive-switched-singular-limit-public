module
public import Impulsive.Proof.Model
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal
namespace ImpulsiveProof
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
  haveI : NeZero d := ⟨by omega⟩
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
def statement_4_3 : Prop :=
  ∀ (d : ℕ) (K : Set (Mode d)) (h : Model K), Bounded (resets K) →
    (∀ V : Factor d, Factor.Invariant K V → Bounded (quotientFast K V) →
      slowMax K ≤ contactRate K V ∧ contactRate K V < ⊤ ∧
      contactRate K V ≤ lowerLimit K ∧
      ∀ r : ℝ, contactRate K V < (r : EReal) →
        ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
          ∀ w : Word K, ∃ T : V.Op, V.Induces (Yword w ε) T ∧
            ‖T‖ ≤ c * Real.exp (r * ε * duration w)) ∧
    (Bounded (fastSet K) →
      lowerLimit K = upperLimit K ∧ upperLimit K = contactRate K (whole h.1))

end ImpulsiveProof

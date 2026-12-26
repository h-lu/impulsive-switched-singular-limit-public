module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Data.EReal.Inv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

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
namespace ImpulsiveProof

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
  (1 : Mat d).submatrix (fun j : Fin (d - ell i) => ⟨ell i + j.val, by omega⟩) id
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

end ImpulsiveProof

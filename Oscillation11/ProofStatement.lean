module
public import Impulsive.Proof.Slow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal
namespace ImpulsiveProof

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
def statement_1_1 : Prop :=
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
      clusters K = Set.Icc ((m - 1 / 8 : ℝ) : EReal) ((1 / 8 : ℝ) : EReal)

end ImpulsiveProof

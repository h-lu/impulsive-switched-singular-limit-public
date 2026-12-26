module
public import Impulsive.Proof.Slow

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal
namespace ImpulsiveProof

/-- A single prefactor and cutoff work at the fixed real rate r, simultaneously
for all small positive ε, all horizons (including zero) and all signals. -/
def UniformBound {d : ℕ} (K : Set (Mode d)) (r : ℝ) : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
    ∀ t : ℝ, 0 ≤ t → ∀ X : Mat d, Observed K ε t X → ‖X‖ ≤ c * Real.exp (r * t)

/-- Theorem 1.3, p. 3. The converse needs no boundedness hypothesis.
The last two comparisons can be strict in two possibly different systems. -/
def statement_1_3 : Prop :=
  (∀ (d : ℕ) (K : Set (Mode d)), Model K →
    (Bounded (fastSet K) →
      ∃ l : ℝ, Tendsto (exponent K) (𝓝[>] 0) (𝓝 (l : EReal)) ∧
        slowMax K ≤ bar K ∧ bar K ≤ tilde K ∧ tilde K ≤ (l : EReal) ∧
        ∀ r : ℝ, l < r → UniformBound K r) ∧
    (∀ r : ℝ, UniformBound K r → Bounded (fastSet K))) ∧
  (∃ (d : ℕ) (K : Set (Mode d)), Model K ∧ Bounded (fastSet K) ∧ bar K < tilde K) ∧
  (∃ (d : ℕ) (K : Set (Mode d)) (l : ℝ), Model K ∧ Bounded (fastSet K) ∧
    Tendsto (exponent K) (𝓝[>] 0) (𝓝 (l : EReal)) ∧ tilde K < (l : EReal))

end ImpulsiveProof

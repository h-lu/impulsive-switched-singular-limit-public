module
public import Impulsive.Proof.Model

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal
namespace ImpulsiveProof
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

end ImpulsiveProof

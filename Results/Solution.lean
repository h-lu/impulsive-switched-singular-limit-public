module
public import Results.ExactDefs
import Oscillation11.Realization
import Bounded13.Comparison
import Bounded13.Examples
import Contact43.Sliding

@[expose] public section
open Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal
namespace Impulsive

private lemma reduced_iff {d : ℕ} (K : Set (Mode d)) (T : Set (Mat d))
    (i j : K) (t : ℝ) (X : Rect (ell j.val) (ell i.val)) :
    Reduced K T i j t X ↔ ImpulsiveProof.Reduced K T i j t X := by
  constructor
  · intro h; induction h with
    | start => exact ImpulsiveProof.Reduced.start
    | mark _ k s hs W hW ih => exact ImpulsiveProof.Reduced.mark ih k s hs W hW
  · intro h; induction h with
    | start => exact Reduced.start
    | mark _ k s hs W hW ih => exact Reduced.mark ih k s hs W hW

private lemma slowWorst_eq {d : ℕ} (K : Set (Mode d)) (T : Set (Mat d)) (t : ℝ) :
    slowWorst K T t = ImpulsiveProof.slowWorst K T t := by
  simp only [slowWorst, ImpulsiveProof.slowWorst, reduced_iff]; rfl

private lemma bar_eq {d : ℕ} (K : Set (Mode d)) :
    bar K = ImpulsiveProof.bar K :=
  congrArg growth (funext fun t => slowWorst_eq K {1} t)

private lemma tilde_eq {d : ℕ} (K : Set (Mode d)) :
    tilde K = ImpulsiveProof.tilde K :=
  congrArg growth (funext fun t => slowWorst_eq K (fastSet K) t)

/-- Theorem 1.1: rational two-mode realization in dimension 56 with equal reduced exponents -1,
oscillatory asymptotic profile estimate, and exact cluster interval [m - 1/8, 1/8]. -/
public theorem theorem_1_1 :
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
      clusters K = Set.Icc ((m - 1 / 8 : ℝ) : EReal) ((1 / 8 : ℝ) : EReal) := by
  obtain ⟨i, j, hij, hΛ, hM, hprops, hfin, hbar, htilde, hprof, hest, m, hm_least, hm_lt, hcl⟩ :=
    ImpulsiveProof.proof_1_1
  exact ⟨i, j, hij, hΛ, hM, hprops, hfin, by rwa [bar_eq], by rwa [tilde_eq],
    hprof, hest, m, hm_least, hm_lt, hcl⟩

/-- Theorem 1.3: comparison of reduced and physical exponents under `Bounded (fastSet K)`,
converse from any uniform exponential bound, and strictness examples for both inequalities. -/
public theorem theorem_1_3 :
  (∀ (d : ℕ) (K : Set (Mode d)), Model K →
    (Bounded (fastSet K) →
      ∃ l : ℝ, Tendsto (exponent K) (𝓝[>] 0) (𝓝 (l : EReal)) ∧
        slowMax K ≤ bar K ∧ bar K ≤ tilde K ∧ tilde K ≤ (l : EReal) ∧
        ∀ r : ℝ, l < r → UniformBound K r) ∧
    (∀ r : ℝ, UniformBound K r → Bounded (fastSet K))) ∧
  (∃ (d : ℕ) (K : Set (Mode d)), Model K ∧ Bounded (fastSet K) ∧ bar K < tilde K) ∧
  (∃ (d : ℕ) (K : Set (Mode d)) (l : ℝ), Model K ∧ Bounded (fastSet K) ∧
    Tendsto (exponent K) (𝓝[>] 0) (𝓝 (l : EReal)) ∧ tilde K < (l : EReal)) := by
  refine ⟨fun d K hM => ?_, ?_, ?_⟩
  · have ⟨hpA, hconv⟩ := ImpulsiveProof.theorem_1_3_partA K hM
    exact ⟨fun hB => by
        obtain ⟨l, hl, h1, h2, h3, h4⟩ := hpA hB
        exact ⟨l, hl, by rwa [bar_eq], by rwa [bar_eq, tilde_eq], by rwa [tilde_eq], h4⟩,
      hconv⟩
  · obtain ⟨d, K, hM, hB, hlt⟩ := ImpulsiveProof.example_5_4
    exact ⟨d, K, hM, hB, by rwa [bar_eq, tilde_eq]⟩
  · obtain ⟨d, K, l, hM, hB, hl, hlt⟩ := ImpulsiveProof.example_5_2
    exact ⟨d, K, l, hM, hB, hl, by rwa [tilde_eq]⟩

/-- Theorem 4.3: contact rate characterization for invariant quotients with bounded fast products,
and equality of physical limits on the full space under `Bounded (fastSet K)`. -/
public theorem theorem_4_3 :
  ∀ (d : ℕ) (K : Set (Mode d)) (h : Model K), Bounded (resets K) →
    (∀ V : Factor d, Factor.Invariant K V → Bounded (quotientFast K V) →
      slowMax K ≤ contactRate K V ∧ contactRate K V < ⊤ ∧
      contactRate K V ≤ lowerLimit K ∧
      ∀ r : ℝ, contactRate K V < (r : EReal) →
        ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
          ∀ w : Word K, ∃ T : V.Op, V.Induces (Yword w ε) T ∧
            ‖T‖ ≤ c * Real.exp (r * ε * duration w)) ∧
    (Bounded (fastSet K) →
      lowerLimit K = upperLimit K ∧ upperLimit K = contactRate K (whole h.1)) :=
  fun d K h hR =>
    let ⟨h1, h2⟩ := ImpulsiveProof.proof_4_3 d K h hR
    ⟨fun V hInv hB => h1 ⟨V.Y, V.Z, V.proper⟩ hInv hB, h2⟩

end Impulsive

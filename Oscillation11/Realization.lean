module
public import Oscillation11.ProofStatement
public import Oscillation11.Auxiliary
public import Impulsive.Rates
public import Impulsive.MatrixExp

/-!
# 56-dimensional realization and proof of Theorem 1.1 (`oscillations.tex` §§3.2–3.3)

Constructs the two rational 56-dimensional modes `mode0, mode1 : Mode 56` (`ell = 28`, `P = 1`,
`Λ mode0 = Λ mode1`), proves `Model K_osc`, idempotent resets annihilating the slow graph,
finite reset submonoid (`⊆ {1, R₀, R₁}`), `bar K_osc = tilde K_osc = -1`, the exact
variation-of-constants estimate (3.10) with `C_T = 81 √2`, Proposition 3.3
(`exponent K_osc ε = q_aux ε` for `0 < ε ≤ 1/256`), and Theorem 1.1 (`proof_1_1`).
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace MeasureTheory intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace ImpulsiveProof

/-! ### Block matrix helpers (`28 = 2 × 14`, `56 = 2 × 28`) -/

private lemma rect_opNorm_le_of_sq {m n : ℕ} (A : Rect m n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℝ (Fin n),
      ∑ i : Fin m, (∑ j : Fin n, A i j * x.ofLp j) ^ 2 ≤ (C * ‖x‖) ^ 2) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  have hsq : ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    simpa [EuclideanSpace.norm_sq_eq, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct] using h x
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg x))

private lemma sum_fin_double {m : ℕ} (f : Fin (2 * m) → ℝ) :
    ∑ k : Fin (2 * m), f k =
      ∑ k : Fin m, f ⟨k.val, by omega⟩ + ∑ k : Fin m, f ⟨m + k.val, by omega⟩ := by
  have he : ∑ k : Fin (m + m), f (finCongr (by omega) k) = ∑ k : Fin (2 * m), f k :=
    Equiv.sum_comp (finCongr (by omega : m + m = 2 * m)) f
  rw [← he, Fin.sum_univ_add]
  rfl

def blk2 {m : ℕ} (A B C D : Mat m) : Mat (2 * m) := Matrix.of fun i j =>
  if hi : i.val < m then
    if hj : j.val < m then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
    else B ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩
  else
    if hj : j.val < m then C ⟨i.val - m, by omega⟩ ⟨j.val, hj⟩
    else D ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩

private lemma blk2_one {m : ℕ} : blk2 (1 : Mat m) 0 0 1 = 1 := by
  ext i j
  simp only [blk2, Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply]
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · simp only [hi, hj, ↓reduceDIte]
    by_cases h : i = j
    · subst h; simp
    · have hne : (⟨i.val, hi⟩ : Fin m) ≠ ⟨j.val, hj⟩ := fun he => h (Fin.ext (by simpa using congrArg Fin.val he))
      simp [h, hne]
  · simp [hi, hj, show i ≠ j from fun he => hj (by rw [← he]; exact hi)]
  · simp [hi, hj, show i ≠ j from fun he => hi (by rw [he]; exact hj)]
  · simp only [hi, hj, ↓reduceDIte]
    by_cases h : i = j
    · subst h; simp
    · have hne : (⟨i.val - m, by omega⟩ : Fin m) ≠ ⟨j.val - m, by omega⟩ := fun he =>
        h (Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega))
      simp [h, hne]

private lemma blk2_add {m : ℕ} (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Mat m) :
    blk2 A₁ B₁ C₁ D₁ + blk2 A₂ B₂ C₂ D₂ = blk2 (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j; simp only [blk2, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> rfl

private lemma blk2_sub {m : ℕ} (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Mat m) :
    blk2 A₁ B₁ C₁ D₁ - blk2 A₂ B₂ C₂ D₂ = blk2 (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext i j; simp only [blk2, Matrix.sub_apply, Matrix.of_apply]; split_ifs <;> rfl

private lemma blk2_neg {m : ℕ} (A B C D : Mat m) :
    -blk2 A B C D = blk2 (-A) (-B) (-C) (-D) := by
  ext i j; simp only [blk2, Matrix.neg_apply, Matrix.of_apply]; split_ifs <;> rfl

private lemma blk2_smul {m : ℕ} (c : ℝ) (A B C D : Mat m) :
    c • blk2 A B C D = blk2 (c • A) (c • B) (c • C) (c • D) := by
  ext i j; simp only [blk2, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; split_ifs <;> rfl

private lemma blk2_zero {m : ℕ} : blk2 (0 : Mat m) 0 0 0 = 0 := by
  ext i j; simp only [blk2, Matrix.zero_apply, Matrix.of_apply]; split_ifs <;> rfl

private lemma blk2_mul {m : ℕ} (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Mat m) :
    blk2 A₁ B₁ C₁ D₁ * blk2 A₂ B₂ C₂ D₂ =
      blk2 (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
           (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_double]
  simp only [blk2, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply]
  split_ifs with hi hj hj'
  · congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_; simp [k.isLt]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ¬(m + k.val < m) := by omega
      simp [hk, show m + k.val - m = k.val by omega]
  · congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_; simp [k.isLt]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ¬(m + k.val < m) := by omega
      simp [hk, show m + k.val - m = k.val by omega]
  · congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_; simp [k.isLt]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ¬(m + k.val < m) := by omega
      simp [hk, show m + k.val - m = k.val by omega]
  · congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_; simp [k.isLt]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ¬(m + k.val < m) := by omega
      simp [hk, show m + k.val - m = k.val by omega]

private lemma rationalEntries_blk2 {m : ℕ} {A B C D : Mat m}
    (hA : RationalEntries A) (hB : RationalEntries B)
    (hC : RationalEntries C) (hD : RationalEntries D) :
    RationalEntries (blk2 A B C D) := fun i j => by
  dsimp only [blk2, Matrix.of_apply]
  split_ifs with hi hj hj'
  · exact hA ⟨i.val, hi⟩ ⟨j.val, hj⟩
  · exact hB ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩
  · exact hC ⟨i.val - m, by omega⟩ ⟨j.val, hj'⟩
  · exact hD ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩

private lemma split_vec_norm_sq {m : ℕ} (x : EuclideanSpace ℝ (Fin (2 * m))) :
    let x₁ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => x.ofLp ⟨i.val, by omega⟩)
    let x₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => x.ofLp ⟨m + i.val, by omega⟩)
    ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  intro x₁ x₂
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  exact sum_fin_double (fun k => x.ofLp k ^ 2)

private lemma blk2_norm_le_sum {m : ℕ} (A B C D : Mat m) :
    ‖blk2 A B C D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  have h1 : blk2 A B C D = blk2 A 0 0 0 + blk2 0 B 0 0 + blk2 0 0 C 0 + blk2 0 0 0 D := by
    simp [blk2_add]
  have hA : ‖blk2 A 0 0 0‖ ≤ ‖A‖ := by
    refine rect_opNorm_le_of_sq _ (norm_nonneg A) fun x => ?_
    let x₁ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => x.ofLp ⟨i.val, by omega⟩)
    let x₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => x.ofLp ⟨m + i.val, by omega⟩)
    rw [sum_fin_double]
    have hs1 : ∑ i : Fin m, (∑ j : Fin (2 * m), blk2 A 0 0 0 ⟨i.val, by omega⟩ j * x.ofLp j) ^ 2 =
        ‖toCLM A x₁‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, toCLM,
        Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_fin_double]
      have h0 : ∑ k : Fin m, blk2 A 0 0 0 ⟨i.val, by omega⟩ ⟨m + k.val, by omega⟩ * x.ofLp ⟨m + k.val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [blk2, i.isLt, show ¬(m + k.val < m) by omega]
      rw [h0, add_zero]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_; simp [blk2, i.isLt, k.isLt, x₁]
    have hs2 : ∑ i : Fin m, (∑ j : Fin (2 * m), blk2 A 0 0 0 ⟨m + i.val, by omega⟩ j * x.ofLp j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have : ∑ j : Fin (2 * m), blk2 A 0 0 0 ⟨m + i.val, by omega⟩ j * x.ofLp j = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [blk2, show ¬(m + i.val < m) by omega]
        simp [this]
    rw [hs1, hs2, add_zero, mul_pow, split_vec_norm_sq x]
    have hop : ‖toCLM A x₁‖ ≤ ‖A‖ * ‖x₁‖ := by simpa [norm_toCLM] using (toCLM A).le_opNorm x₁
    nlinarith [sq_nonneg ‖x₂‖, norm_nonneg (toCLM A x₁), mul_nonneg (norm_nonneg A) (norm_nonneg x₁),
      sq_nonneg ‖A‖]
  have hB : ‖blk2 0 B 0 0‖ ≤ ‖B‖ := by
    refine rect_opNorm_le_of_sq _ (norm_nonneg B) fun x => ?_
    let x₁ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => x.ofLp ⟨i.val, by omega⟩)
    let x₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => x.ofLp ⟨m + i.val, by omega⟩)
    rw [sum_fin_double]
    have hs1 : ∑ i : Fin m, (∑ j : Fin (2 * m), blk2 0 B 0 0 ⟨i.val, by omega⟩ j * x.ofLp j) ^ 2 =
        ‖toCLM B x₂‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, toCLM,
        Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_fin_double]
      have h0 : ∑ k : Fin m, blk2 0 B 0 0 ⟨i.val, by omega⟩ ⟨k.val, by omega⟩ * x.ofLp ⟨k.val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [blk2, i.isLt, k.isLt]
      rw [h0, zero_add]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      simp [blk2, i.isLt, show ¬(m + k.val < m) by omega, show m + k.val - m = k.val by omega, x₂]
    have hs2 : ∑ i : Fin m, (∑ j : Fin (2 * m), blk2 0 B 0 0 ⟨m + i.val, by omega⟩ j * x.ofLp j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have : ∑ j : Fin (2 * m), blk2 0 B 0 0 ⟨m + i.val, by omega⟩ j * x.ofLp j = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [blk2, show ¬(m + i.val < m) by omega]
        simp [this]
    rw [hs1, hs2, add_zero, mul_pow, split_vec_norm_sq x]
    have hop : ‖toCLM B x₂‖ ≤ ‖B‖ * ‖x₂‖ := by simpa [norm_toCLM] using (toCLM B).le_opNorm x₂
    nlinarith [sq_nonneg ‖x₁‖, norm_nonneg (toCLM B x₂), mul_nonneg (norm_nonneg B) (norm_nonneg x₂),
      sq_nonneg ‖B‖]
  have hC : ‖blk2 0 0 C 0‖ ≤ ‖C‖ := by
    refine rect_opNorm_le_of_sq _ (norm_nonneg C) fun x => ?_
    let x₁ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => x.ofLp ⟨i.val, by omega⟩)
    let x₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => x.ofLp ⟨m + i.val, by omega⟩)
    rw [sum_fin_double]
    have hs1 : ∑ i : Fin m, (∑ j : Fin (2 * m), blk2 0 0 C 0 ⟨i.val, by omega⟩ j * x.ofLp j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have : ∑ j : Fin (2 * m), blk2 0 0 C 0 ⟨i.val, by omega⟩ j * x.ofLp j = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [blk2, i.isLt]
        simp [this]
    have hs2 : ∑ i : Fin m, (∑ j : Fin (2 * m), blk2 0 0 C 0 ⟨m + i.val, by omega⟩ j * x.ofLp j) ^ 2 =
        ‖toCLM C x₁‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, toCLM,
        Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_fin_double]
      have h0 : ∑ k : Fin m, blk2 0 0 C 0 ⟨m + i.val, by omega⟩ ⟨m + k.val, by omega⟩ * x.ofLp ⟨m + k.val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [blk2, show ¬(m + i.val < m) by omega, show ¬(m + k.val < m) by omega]
      rw [h0, add_zero]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      simp [blk2, show ¬(m + i.val < m) by omega, show m + i.val - m = i.val by omega, k.isLt, x₁]
    rw [hs1, hs2, zero_add, mul_pow, split_vec_norm_sq x]
    have hop : ‖toCLM C x₁‖ ≤ ‖C‖ * ‖x₁‖ := by simpa [norm_toCLM] using (toCLM C).le_opNorm x₁
    nlinarith [sq_nonneg ‖x₂‖, norm_nonneg (toCLM C x₁), mul_nonneg (norm_nonneg C) (norm_nonneg x₁),
      sq_nonneg ‖C‖]
  have hD : ‖blk2 0 0 0 D‖ ≤ ‖D‖ := by
    refine rect_opNorm_le_of_sq _ (norm_nonneg D) fun x => ?_
    let x₁ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => x.ofLp ⟨i.val, by omega⟩)
    let x₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => x.ofLp ⟨m + i.val, by omega⟩)
    rw [sum_fin_double]
    have hs1 : ∑ i : Fin m, (∑ j : Fin (2 * m), blk2 0 0 0 D ⟨i.val, by omega⟩ j * x.ofLp j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have : ∑ j : Fin (2 * m), blk2 0 0 0 D ⟨i.val, by omega⟩ j * x.ofLp j = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [blk2, i.isLt]
        simp [this]
    have hs2 : ∑ i : Fin m, (∑ j : Fin (2 * m), blk2 0 0 0 D ⟨m + i.val, by omega⟩ j * x.ofLp j) ^ 2 =
        ‖toCLM D x₂‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, toCLM,
        Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_fin_double]
      have h0 : ∑ k : Fin m, blk2 0 0 0 D ⟨m + i.val, by omega⟩ ⟨k.val, by omega⟩ * x.ofLp ⟨k.val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [blk2, show ¬(m + i.val < m) by omega, k.isLt]
      rw [h0, zero_add]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      simp [blk2, show ¬(m + i.val < m) by omega, show m + i.val - m = i.val by omega,
        show ¬(m + k.val < m) by omega, show m + k.val - m = k.val by omega, x₂]
    rw [hs1, hs2, zero_add, mul_pow, split_vec_norm_sq x]
    have hop : ‖toCLM D x₂‖ ≤ ‖D‖ * ‖x₂‖ := by simpa [norm_toCLM] using (toCLM D).le_opNorm x₂
    nlinarith [sq_nonneg ‖x₁‖, norm_nonneg (toCLM D x₂), mul_nonneg (norm_nonneg D) (norm_nonneg x₂),
      sq_nonneg ‖D‖]
  rw [h1]
  have t1 : ‖blk2 A 0 0 0 + blk2 0 B 0 0 + blk2 0 0 C 0 + blk2 0 0 0 D‖ ≤
      ‖blk2 A 0 0 0‖ + ‖blk2 0 B 0 0‖ + ‖blk2 0 0 C 0‖ + ‖blk2 0 0 0 D‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_add_le _ _
  linarith

private lemma blk2_diag_norm_le {m : ℕ} (A B : Mat m) :
    ‖blk2 A 0 0 B‖ ≤ max ‖A‖ ‖B‖ := by
  refine rect_opNorm_le_of_sq _ (le_max_of_le_left (norm_nonneg A)) fun x => ?_
  let x₁ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => x.ofLp ⟨i.val, by omega⟩)
  let x₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => x.ofLp ⟨m + i.val, by omega⟩)
  rw [sum_fin_double]
  have hs1 : ∑ i : Fin m, (∑ j : Fin (2 * m), blk2 A 0 0 B ⟨i.val, by omega⟩ j * x.ofLp j) ^ 2 =
      ‖toCLM A x₁‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, toCLM,
      Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_fin_double]
    have h0 : ∑ k : Fin m, blk2 A 0 0 B ⟨i.val, by omega⟩ ⟨m + k.val, by omega⟩ * x.ofLp ⟨m + k.val, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [blk2, i.isLt, show ¬(m + k.val < m) by omega]
    rw [h0, add_zero]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_; simp [blk2, i.isLt, k.isLt, x₁]
  have hs2 : ∑ i : Fin m, (∑ j : Fin (2 * m), blk2 A 0 0 B ⟨m + i.val, by omega⟩ j * x.ofLp j) ^ 2 =
      ‖toCLM B x₂‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, toCLM,
      Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_fin_double]
    have h0 : ∑ k : Fin m, blk2 A 0 0 B ⟨m + i.val, by omega⟩ ⟨k.val, by omega⟩ * x.ofLp ⟨k.val, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [blk2, show ¬(m + i.val < m) by omega, k.isLt]
    rw [h0, zero_add]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    simp [blk2, show ¬(m + i.val < m) by omega, show m + i.val - m = i.val by omega,
      show ¬(m + k.val < m) by omega, show m + k.val - m = k.val by omega, x₂]
  rw [hs1, hs2, mul_pow, split_vec_norm_sq x]
  have h1 : ‖toCLM A x₁‖ ≤ max ‖A‖ ‖B‖ * ‖x₁‖ :=
    ((toCLM A).le_opNorm x₁).trans (by rw [norm_toCLM]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h2 : ‖toCLM B x₂‖ ≤ max ‖A‖ ‖B‖ * ‖x₂‖ :=
    ((toCLM B).le_opNorm x₂).trans (by rw [norm_toCLM]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have h1s : ‖toCLM A x₁‖ ^ 2 ≤ (max ‖A‖ ‖B‖) ^ 2 * ‖x₁‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2s : ‖toCLM B x₂‖ ^ 2 ≤ (max ‖A‖ ‖B‖) ^ 2 * ‖x₂‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  linarith

private lemma blk2_shear_norm_le {m : ℕ} (Φ : Mat m) {s : ℝ} (hs : 0 ≤ s) :
    ‖blk2 (Real.exp (-s) • Φ) 0 ((s * Real.exp (-s)) • Φ) (Real.exp (-s) • Φ)‖ ≤
      (1 + s) * Real.exp (-s) * ‖Φ‖ := by
  have hfac : blk2 (Real.exp (-s) • Φ) 0 ((s * Real.exp (-s)) • Φ) (Real.exp (-s) • Φ) =
      Real.exp (-s) • (blk2 1 0 (s • 1) 1 * blk2 Φ 0 0 Φ) := by
    rw [blk2_mul, blk2_smul]
    simp [smul_smul, mul_comm]
  rw [hfac, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hshear : ‖blk2 (1 : Mat m) 0 (s • 1) 1‖ ≤ 1 + s := by
    refine rect_opNorm_le_of_sq _ (by linarith) fun x => ?_
    let x₁ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => x.ofLp ⟨i.val, by omega⟩)
    let x₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => x.ofLp ⟨m + i.val, by omega⟩)
    rw [sum_fin_double, mul_pow, split_vec_norm_sq x]
    have hs1 : ∑ i : Fin m, (∑ j : Fin (2 * m), blk2 (1 : Mat m) 0 (s • 1) 1 ⟨i.val, by omega⟩ j * x.ofLp j) ^ 2 =
        ‖x₁‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_fin_double]
      have h0 : ∑ k : Fin m, blk2 (1 : Mat m) 0 (s • 1) 1 ⟨i.val, by omega⟩ ⟨m + k.val, by omega⟩ * x.ofLp ⟨m + k.val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [blk2, i.isLt, show ¬(m + k.val < m) by omega]
      rw [h0, add_zero]
      congr 1
      refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ i) h) |>.trans ?_
      · simp [blk2, i.isLt, k.isLt, Matrix.one_apply, show i.val ≠ k.val from fun he => hk (Fin.ext he.symm)]
      · simp [blk2, i.isLt, Matrix.one_apply, x₁]
    have hs2 : ∑ i : Fin m, (∑ j : Fin (2 * m), blk2 (1 : Mat m) 0 (s • 1) 1 ⟨m + i.val, by omega⟩ j * x.ofLp j) ^ 2 =
        ∑ i : Fin m, (s * x₁.ofLp i + x₂.ofLp i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_fin_double]
      congr 1
      have h1 : ∑ k : Fin m, blk2 (1 : Mat m) 0 (s • 1) 1 ⟨m + i.val, by omega⟩ ⟨k.val, by omega⟩ * x.ofLp ⟨k.val, by omega⟩ =
          s * x₁.ofLp i := by
        refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ i) h) |>.trans ?_
        · simp [blk2, show ¬(m + i.val < m) by omega, show m + i.val - m = i.val by omega,
            k.isLt, Matrix.one_apply, show i.val ≠ k.val from fun he => hk (Fin.ext he.symm)]
        · simp [blk2, show ¬(m + i.val < m) by omega, show m + i.val - m = i.val by omega,
            i.isLt, Matrix.one_apply, x₁]
      have h2 : ∑ k : Fin m, blk2 (1 : Mat m) 0 (s • 1) 1 ⟨m + i.val, by omega⟩ ⟨m + k.val, by omega⟩ * x.ofLp ⟨m + k.val, by omega⟩ =
          x₂.ofLp i := by
        refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ i) h) |>.trans ?_
        · simp [blk2, show ¬(m + i.val < m) by omega, show m + i.val - m = i.val by omega,
            show ¬(m + k.val < m) by omega, show m + k.val - m = k.val by omega,
            Matrix.one_apply, show i.val ≠ k.val from fun he => hk (Fin.ext he.symm)]
        · simp [blk2, show ¬(m + i.val < m) by omega, show m + i.val - m = i.val by omega,
            Matrix.one_apply, x₂]
      rw [h1, h2]
    rw [hs1, hs2]
    have hpt : ∑ i : Fin m, (s * x₁.ofLp i + x₂.ofLp i) ^ 2 ≤
        (1 + s) * (s * ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (x₁.ofLp i - x₂.ofLp i)]
    nlinarith [sq_nonneg ‖x₁‖, sq_nonneg ‖x₂‖, sq_nonneg s]
  have hdiag : ‖blk2 Φ 0 0 Φ‖ ≤ ‖Φ‖ := by
    simpa using blk2_diag_norm_le Φ Φ
  calc Real.exp (-s) * ‖blk2 (1 : Mat m) 0 (s • 1) 1 * blk2 Φ 0 0 Φ‖
      ≤ Real.exp (-s) * (‖blk2 (1 : Mat m) 0 (s • 1) 1‖ * ‖blk2 Φ 0 0 Φ‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (Real.exp_pos _).le
    _ ≤ Real.exp (-s) * ((1 + s) * ‖Φ‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hshear hdiag (norm_nonneg _) (by linarith))
          (Real.exp_pos _).le
    _ = (1 + s) * Real.exp (-s) * ‖Φ‖ := by ring

/-! ### Explicit 56-dimensional realization `K_osc = {mode0, mode1}` -/

def D_osc : Mat 28 := blk2 (F_aux - 1) 0 1 (F_aux - 1)
def C_osc : Mat 28 := blk2 A_aux 0 0 A_aux
def Λ_osc : Mat 56 := blk2 (C_osc - 1) C_osc D_osc D_osc

/-- Reset map `(y₁, y₂, w₁, w₂) ↦ (0, 0, Q (y₂ + w₂), Q (y₂ + w₂))`. -/
def mkReset (Q : Mat 14) : Mat 56 :=
  let Qpair : Mat 28 := blk2 0 Q 0 Q
  blk2 0 0 Qpair Qpair

def R₀_osc : Mat 56 := mkReset 1
def R₁_osc : Mat 56 := mkReset Q_aux

def mode0 : Mode 56 := (⟨28, by omega⟩, 1, Λ_osc, R₀_osc)
def mode1 : Mode 56 := (⟨28, by omega⟩, 1, Λ_osc, R₁_osc)
def K_osc : Set (Mode 56) := {mode0, mode1}

lemma norm_C_osc_le : ‖C_osc‖ ≤ 9 / 8 := by
  refine (blk2_diag_norm_le A_aux A_aux).trans ?_
  simpa using norm_A_aux_le

lemma exp_D_plus_eps_C (ε s : ℝ) :
    exp (s • (D_osc + ε • C_osc)) =
      blk2 (Real.exp (-s) • exp (s • B_aux ε)) 0
           ((s * Real.exp (-s)) • exp (s • B_aux ε))
           (Real.exp (-s) • exp (s • B_aux ε)) := by
  let Φ : ℝ → Mat 28 := fun t =>
    blk2 (Real.exp (-t) • exp (t • B_aux ε)) 0
         ((t * Real.exp (-t)) • exp (t • B_aux ε))
         (Real.exp (-t) • exp (t • B_aux ε))
  have hM_eq : D_osc + ε • C_osc = blk2 (B_aux ε - 1) 0 1 (B_aux ε - 1) := by
    rw [D_osc, C_osc, blk2_smul (m := 14), blk2_add (m := 14)]
    congr 1
    · ext i j; simp [B_aux]; ring
    · simp
    · simp
    · ext i j; simp [B_aux]; ring
  have h0 : Φ 0 = 1 := by
    simp [Φ, blk2_one]
  have hd : ∀ t : ℝ, HasDerivAt Φ ((D_osc + ε • C_osc) * Φ t) t := fun t => by
    let L1 : Mat 14 →ₗ[ℝ] Mat 28 :=
      { toFun := fun X => blk2 X 0 0 X
        map_add' := fun X Y => by rw [blk2_add (m := 14)]; simp
        map_smul' := fun c X => by rw [blk2_smul (m := 14)]; simp }
    let L2 : Mat 14 →ₗ[ℝ] Mat 28 :=
      { toFun := fun X => blk2 0 0 X 0
        map_add' := fun X Y => by rw [blk2_add (m := 14)]; simp
        map_smul' := fun c X => by rw [blk2_smul (m := 14)]; simp }
    let cL1 : Mat 14 →L[ℝ] Mat 28 := L1.toContinuousLinearMap
    let cL2 : Mat 14 →L[ℝ] Mat 28 := L2.toContinuousLinearMap
    have he : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have hte : HasDerivAt (fun u : ℝ => u * Real.exp (-u)) (Real.exp (-t) - t * Real.exp (-t)) t := by
      convert (hasDerivAt_id' t).mul he using 1; ring
    have hexp : HasDerivAt (fun u : ℝ => exp (u • B_aux ε)) (B_aux ε * exp (t • B_aux ε)) t :=
      hasDerivAt_exp_smul_left (B_aux ε) t
    have hd1 : HasDerivAt (fun u : ℝ => Real.exp (-u) • exp (u • B_aux ε))
        ((-Real.exp (-t)) • exp (t • B_aux ε) + Real.exp (-t) • (B_aux ε * exp (t • B_aux ε))) t := by
      convert he.smul hexp using 1; abel
    have hd2 : HasDerivAt (fun u : ℝ => (u * Real.exp (-u)) • exp (u • B_aux ε))
        ((Real.exp (-t) - t * Real.exp (-t)) • exp (t • B_aux ε) +
          (t * Real.exp (-t)) • (B_aux ε * exp (t • B_aux ε))) t := by
      convert hte.smul hexp using 1; abel
    have htot := (cL1.hasFDerivAt.comp_hasDerivAt t hd1).add (cL2.hasFDerivAt.comp_hasDerivAt t hd2)
    have hfun : Φ = fun u : ℝ => cL1 (Real.exp (-u) • exp (u • B_aux ε)) +
        cL2 ((u * Real.exp (-u)) • exp (u • B_aux ε)) :=
      funext fun u => by simp only [Φ, cL1, cL2, L1, L2, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk]; rw [blk2_add (m := 14)]; simp
    rw [hfun]
    refine htot.congr_deriv ?_
    rw [hM_eq]
    have hL : cL1 ((-Real.exp (-t)) • exp (t • B_aux ε) + Real.exp (-t) • (B_aux ε * exp (t • B_aux ε))) +
        cL2 ((Real.exp (-t) - t * Real.exp (-t)) • exp (t • B_aux ε) + (t * Real.exp (-t)) • (B_aux ε * exp (t • B_aux ε))) =
        blk2 ((-Real.exp (-t)) • exp (t • B_aux ε) + Real.exp (-t) • (B_aux ε * exp (t • B_aux ε))) 0
             ((Real.exp (-t) - t * Real.exp (-t)) • exp (t • B_aux ε) + (t * Real.exp (-t)) • (B_aux ε * exp (t • B_aux ε)))
             ((-Real.exp (-t)) • exp (t • B_aux ε) + Real.exp (-t) • (B_aux ε * exp (t • B_aux ε))) := by
      dsimp only [cL1, cL2, L1, L2, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rw [blk2_add (m := 14)]; simp
    rw [hL]
    have hRHS : blk2 (B_aux ε - 1) 0 1 (B_aux ε - 1) *
        (cL1 (Real.exp (-t) • exp (t • B_aux ε)) + cL2 ((t * Real.exp (-t)) • exp (t • B_aux ε))) =
        blk2 (B_aux ε - 1) 0 1 (B_aux ε - 1) * Φ t := by
      congr 1; exact (congrFun hfun.symm t)
    rw [hRHS]
    dsimp only [Φ]
    rw [blk2_mul (m := 14)]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add]
    congr 1
    · ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_eq_mul]; ring
    · ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_eq_mul]; ring
    · ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_eq_mul]; ring
  exact (mat_exp_eq_of_ode (D_osc + ε • C_osc) Φ h0 hd s).symm

lemma norm_exp_D_plus_eps_C_le {ε s : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hs : 0 ≤ s) :
    ‖exp (s • (D_osc + ε • C_osc))‖ ≤ (1 + s) * Real.exp (-s / 2) := by
  rw [exp_D_plus_eps_C]
  calc ‖blk2 (Real.exp (-s) • exp (s • B_aux ε)) 0
            ((s * Real.exp (-s)) • exp (s • B_aux ε)) (Real.exp (-s) • exp (s • B_aux ε))‖
      ≤ (1 + s) * Real.exp (-s) * ‖exp (s • B_aux ε)‖ := blk2_shear_norm_le _ hs
    _ ≤ (1 + s) * Real.exp (-s) * Real.exp (-ε * s / 8) :=
        mul_le_mul_of_nonneg_left (norm_exp_B_aux_le hε0 hε1 hs) (by positivity)
    _ ≤ (1 + s) * Real.exp (-s / 2) := by
        have he1 : Real.exp (-ε * s / 8) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have he2 : Real.exp (-s) ≤ Real.exp (-s / 2) := Real.exp_le_exp.mpr (by linarith)
        have h1 : Real.exp (-s) * Real.exp (-ε * s / 8) ≤ Real.exp (-s / 2) :=
          (mul_le_of_le_one_right (Real.exp_pos _).le he1).trans he2
        nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + s by linarith)]

lemma norm_exp_D_plus_eps_C_weighted {ε s : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hs : 0 ≤ s) :
    Real.exp (ε * s / 2) * ‖exp (s • (D_osc + ε • C_osc))‖ ≤ (1 + s) * Real.exp (-s / 2) := by
  rw [exp_D_plus_eps_C]
  calc Real.exp (ε * s / 2) * ‖blk2 (Real.exp (-s) • exp (s • B_aux ε)) 0
            ((s * Real.exp (-s)) • exp (s • B_aux ε)) (Real.exp (-s) • exp (s • B_aux ε))‖
      ≤ Real.exp (ε * s / 2) * ((1 + s) * Real.exp (-s) * ‖exp (s • B_aux ε)‖) :=
        mul_le_mul_of_nonneg_left (blk2_shear_norm_le _ hs) (Real.exp_pos _).le
    _ ≤ Real.exp (ε * s / 2) * ((1 + s) * Real.exp (-s) * Real.exp (-ε * s / 8)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_exp_B_aux_le hε0 hε1 hs) (by positivity))
          (Real.exp_pos _).le
    _ = (1 + s) * Real.exp (-(1 + ε / 8 - ε / 2) * s) := by
        have h : Real.exp (ε * s / 2) * Real.exp (-s) * Real.exp (-ε * s / 8) =
            Real.exp (-(1 + ε / 8 - ε / 2) * s) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.exp (ε * s / 2) * ((1 + s) * Real.exp (-s) * Real.exp (-ε * s / 8))
            = (1 + s) * (Real.exp (ε * s / 2) * Real.exp (-s) * Real.exp (-ε * s / 8)) := by ring
          _ = (1 + s) * Real.exp (-(1 + ε / 8 - ε / 2) * s) := by rw [h]
    _ ≤ (1 + s) * Real.exp (-s / 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
        nlinarith

lemma D_osc_hurwitz : ∀ z ∈ eigenvalues D_osc, z.re < 0 := by
  intro z hz
  have hrad : ∀ s : ℝ, 0 ≤ s → Real.exp (s * z.re) ≤ (1 + s) * Real.exp (-s) := fun s hs => by
    have h1 : Real.exp (s * z.re) ≤ gelfandRadius (toCLM (exp (s • D_osc))) := by
      have hev := gelfandRadius_exp_ge_of_mem_eigenvalues D_osc hz hs
      simpa [mul_comm] using hev
    have h2 : gelfandRadius (toCLM (exp (s • D_osc))) ≤ ‖exp (s • D_osc)‖ := by
      simpa [norm_toCLM] using gelfandRadius_le_norm (toCLM (exp (s • D_osc)))
    have h3 : ‖exp (s • D_osc)‖ ≤ (1 + s) * Real.exp (-s) := by
      rw [show s • D_osc = s • (D_osc + (0 : ℝ) • C_osc) by simp, exp_D_plus_eps_C]
      calc ‖blk2 (Real.exp (-s) • exp (s • B_aux 0)) 0
                ((s * Real.exp (-s)) • exp (s • B_aux 0)) (Real.exp (-s) • exp (s • B_aux 0))‖
          ≤ (1 + s) * Real.exp (-s) * ‖exp (s • B_aux 0)‖ := blk2_shear_norm_le _ hs
        _ ≤ (1 + s) * Real.exp (-s) * Real.exp (-(0 : ℝ) * s / 8) :=
            mul_le_mul_of_nonneg_left (norm_exp_B_aux_le le_rfl zero_le_one hs) (by positivity)
        _ = (1 + s) * Real.exp (-s) := by simp
    exact (h1.trans h2).trans h3
  by_contra hge; push Not at hge
  have hpos : 0 < z.re + 1 := by linarith
  let s : ℝ := 2 / (z.re + 1) ^ 2 + 2 / (z.re + 1)
  have hs : 0 ≤ s := by positivity
  have hbound : Real.exp (s * (z.re + 1)) ≤ 1 + s := by
    have := hrad s hs
    have h := mul_le_mul_of_nonneg_right this (Real.exp_pos s).le
    rw [show s * (z.re + 1) = s * z.re + s by ring, Real.exp_add]
    calc Real.exp (s * z.re) * Real.exp s
        ≤ (1 + s) * Real.exp (-s) * Real.exp s := h
      _ = (1 + s) * (Real.exp (-s) * Real.exp s) := by ring
      _ = (1 + s) * Real.exp (-s + s) := by rw [← Real.exp_add]
      _ = 1 + s := by simp
  have hquad : 1 + s * (z.re + 1) + (s * (z.re + 1)) ^ 2 / 2 ≤ Real.exp (s * (z.re + 1)) := by
    have ht := Real.sum_le_exp_of_nonneg (mul_nonneg hs hpos.le) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at ht
    norm_num at ht; linarith
  have hcontra : s < s * (z.re + 1) + (s * (z.re + 1)) ^ 2 / 2 := by
    have hs1 : 2 < s * (z.re + 1) := by
      simp only [s]; field_simp [hpos.ne']; nlinarith
    have hs2 : 2 / (z.re + 1) ≤ s := by simp only [s]; linarith [show 0 ≤ 2 / (z.re + 1) ^ 2 by positivity]
    have hsm : s < (s * (z.re + 1)) ^ 2 / 2 := by
      have h' : 2 * s < s ^ 2 * (z.re + 1) ^ 2 := by
        have hpos_s : 0 < s := by positivity
        have : 2 < s * (z.re + 1) ^ 2 := by
          simp only [s]; field_simp [hpos.ne']; nlinarith
        nlinarith
      nlinarith
    linarith [mul_nonneg hs hpos.le]
  linarith

lemma D_osc_isUnit : IsUnit D_osc.det := by
  refine isUnit_iff_ne_zero.mpr fun hdet => ?_
  have hmem : (0 : ℂ) ∈ eigenvalues D_osc := by
    unfold eigenvalues
    rw [spectrum.mem_iff]
    simp only [map_zero, zero_sub, IsUnit.neg_iff]
    intro hu
    have hcd : (D_osc.map Complex.ofReal).det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero
    have hmap : (D_osc.map Complex.ofReal).det = (D_osc.det : ℂ) := by
      exact (Complex.ofRealHom.map_det D_osc).symm
    rw [hmap, hdet, Complex.ofReal_zero] at hcd
    exact hcd rfl
  have := D_osc_hurwitz 0 hmem
  simp at this

lemma mode0_ne_mode1 : mode0 ≠ mode1 := by
  intro h
  have hR : R₀_osc = R₁_osc := congrArg (fun m => m.2.2.2) h
  have hent := congrFun (congrFun hR ⟨28, by omega⟩) ⟨18, by omega⟩
  simp [R₀_osc, R₁_osc, mkReset, blk2, Q_aux, J_aux, H_aux, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.one_apply] at hent

lemma mkReset_mul (Q₁ Q₂ : Mat 14) : mkReset Q₁ * mkReset Q₂ = mkReset (Q₁ * Q₂) := by
  rw [mkReset, mkReset, mkReset]
  change blk2 (m := 28) 0 0 (blk2 (m := 14) 0 Q₁ 0 Q₁) (blk2 (m := 14) 0 Q₁ 0 Q₁) *
    blk2 (m := 28) 0 0 (blk2 (m := 14) 0 Q₂ 0 Q₂) (blk2 (m := 14) 0 Q₂ 0 Q₂) = _
  rw [blk2_mul (m := 28)]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hqp : blk2 (m := 14) 0 Q₁ 0 Q₁ * blk2 (m := 14) 0 Q₂ 0 Q₂ =
      blk2 (m := 14) 0 (Q₁ * Q₂) 0 (Q₁ * Q₂) := by
    rw [blk2_mul (m := 14)]; simp
  rw [hqp]

lemma mode_slowRows (m : Mode 56) (hm : m.1.val = 28) :
    slowRows m * (slowRows m).transpose = 1 := by
  ext i j; simp [slowRows, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply]

private lemma model_props_mode (Q : Mat 14) (hQ_rat : RationalEntries Q) (hQ_idem : Q * Q = Q) :
    let m : Mode 56 := (⟨28, by omega⟩, 1, Λ_osc, mkReset Q)
    ell m = 28 ∧ P m = 1 ∧ RationalEntries (P m) ∧
    RationalEntries (Λ m) ∧ RationalEntries (R m) ∧
    R m * R m = R m ∧ R m * proj m = 0 ∧
    M m = -1 ∧ R m * J m = 0 ∧
    F m = blk2 0 0 D_osc D_osc ∧
    G m = blk2 (C_osc - 1) C_osc 0 0 := by
  intro m
  have hrat1 : RationalEntries (1 : Mat 56) := fun i j => by
    by_cases h : i = j
    · subst h; exact ⟨1, by simp [Matrix.one_apply]⟩
    · exact ⟨0, by simp [Matrix.one_apply, h]⟩
  have hrat1_28 : RationalEntries (1 : Mat 28) := fun i j => by
    by_cases h : i = j
    · subst h; exact ⟨1, by simp [Matrix.one_apply]⟩
    · exact ⟨0, by simp [Matrix.one_apply, h]⟩
  have hrat_D : RationalEntries D_osc := by
    refine rationalEntries_blk2 ?_ (fun _ _ => ⟨0, by simp⟩) (fun i j => ?_) ?_
    · intro i j; obtain ⟨q, hq⟩ := rationalEntries_F_aux i j
      by_cases h : i = j
      · subst h; exact ⟨q - 1, by simp [hq, Matrix.one_apply]⟩
      · exact ⟨q, by simp [hq, Matrix.one_apply, h]⟩
    · by_cases h : i = j
      · subst h; exact ⟨1, by simp [Matrix.one_apply]⟩
      · exact ⟨0, by simp [Matrix.one_apply, h]⟩
    · intro i j; obtain ⟨q, hq⟩ := rationalEntries_F_aux i j
      by_cases h : i = j
      · subst h; exact ⟨q - 1, by simp [hq, Matrix.one_apply]⟩
      · exact ⟨q, by simp [hq, Matrix.one_apply, h]⟩
  have hrat_C : RationalEntries C_osc :=
    rationalEntries_blk2 rationalEntries_A_aux (fun _ _ => ⟨0, by simp⟩)
      (fun _ _ => ⟨0, by simp⟩) rationalEntries_A_aux
  have hrat_Λ : RationalEntries Λ_osc :=
    rationalEntries_blk2 (fun i j => by
      obtain ⟨q1, h1⟩ := hrat_C i j; obtain ⟨q2, h2⟩ := hrat1_28 i j
      exact ⟨q1 - q2, by simp [h1, h2]⟩) hrat_C hrat_D hrat_D
  have hrat_R : RationalEntries (mkReset Q) := by
    have hqp : RationalEntries (blk2 (0 : Mat 14) Q 0 Q) :=
      rationalEntries_blk2 (fun _ _ => ⟨0, by simp⟩) hQ_rat (fun _ _ => ⟨0, by simp⟩) hQ_rat
    exact rationalEntries_blk2 (fun _ _ => ⟨0, by simp⟩) (fun _ _ => ⟨0, by simp⟩) hqp hqp
  -- Extract slow/fast blocks of `Λ_osc`
  have hrow_s : ∀ {n : ℕ} (X : Rect 56 n) (i : Fin (ell m)) (k : Fin n),
      (slowRows m * X) i k = X ⟨i.val, by have := i.isLt; dsimp [m, ell] at *; omega⟩ k := by
    intro n X i k
    have hi : i.val < 28 := by have := i.isLt; dsimp [m, ell] at *; omega
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.val, by omega⟩]
    · simp [slowRows, Matrix.submatrix_apply, Matrix.one_apply,
        show Fin.castLE (Nat.le_of_lt_succ m.1.isLt) i = ⟨i.val, by omega⟩ from Fin.ext rfl]
    · intro l _ hl
      have hne : Fin.castLE (Nat.le_of_lt_succ m.1.isLt) i ≠ l := fun he =>
        hl (Fin.ext (by have := congrArg Fin.val he.symm; dsimp at this ⊢; exact this))
      simp [slowRows, Matrix.submatrix_apply, Matrix.one_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrow_f : ∀ {n : ℕ} (X : Rect 56 n) (i : Fin (56 - ell m)) (k : Fin n),
      (fastRows m * X) i k = X ⟨28 + i.val, by have := i.isLt; dsimp [m, ell] at *; omega⟩ k := by
    intro n X i k
    have hi : i.val < 28 := by have := i.isLt; dsimp [m, ell] at *; omega
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨28 + i.val, by omega⟩]
    · simp [fastRows, Matrix.submatrix_apply, Matrix.one_apply, show ell m = 28 from rfl]
    · intro l _ hl
      have hne : (⟨ell m + i.val, fastRows._proof_2 m i⟩ : Fin 56) ≠ l := fun he =>
        hl (Fin.ext (by have := congrArg Fin.val he.symm; dsimp [m, ell] at this ⊢; omega))
      simp [fastRows, Matrix.submatrix_apply, Matrix.one_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcol_s : ∀ {n : ℕ} (X : Rect n 56) (r : Fin n) (c : Fin (ell m)),
      (X * (slowRows m).transpose) r c =
        X r ⟨c.val, by have := c.isLt; dsimp [m, ell] at *; omega⟩ := by
    intro n X r c
    have hc : c.val < 28 := by have := c.isLt; dsimp [m, ell] at *; omega
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨c.val, by omega⟩]
    · simp [slowRows, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply,
        show Fin.castLE (Nat.le_of_lt_succ m.1.isLt) c = ⟨c.val, by omega⟩ from Fin.ext rfl]
    · intro l _ hl
      have hne : Fin.castLE (Nat.le_of_lt_succ m.1.isLt) c ≠ l := fun he =>
        hl (Fin.ext (by have := congrArg Fin.val he.symm; dsimp at this ⊢; exact this))
      simp [slowRows, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcol_f : ∀ {n : ℕ} (X : Rect n 56) (r : Fin n) (c : Fin (56 - ell m)),
      (X * (fastRows m).transpose) r c =
        X r ⟨28 + c.val, by have := c.isLt; dsimp [m, ell] at *; omega⟩ := by
    intro n X r c
    have hc : c.val < 28 := by have := c.isLt; dsimp [m, ell] at *; omega
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨28 + c.val, by omega⟩]
    · simp [fastRows, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply,
        show ell m = 28 from rfl]
    · intro l _ hl
      have hne : (⟨ell m + c.val, fastRows._proof_2 m c⟩ : Fin 56) ≠ l := fun he =>
        hl (Fin.ext (by have := congrArg Fin.val he.symm; dsimp [m, ell] at this ⊢; omega))
      simp [fastRows, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAm : A m = C_osc - 1 := by
    ext i j
    have hi : i.val < 28 := by have := i.isLt; dsimp [m, ell] at *; omega
    have hj : j.val < 28 := by have := j.isLt; dsimp [m, ell] at *; omega
    rw [A, show P m = 1 from rfl, inv_one, Matrix.mul_one, hcol_s (slowRows m * Λ m) i j,
        hrow_s (Λ m) i ⟨j.val, by omega⟩]
    change blk2 (C_osc - 1) C_osc D_osc D_osc ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = _
    simp [blk2, hi, hj, Matrix.one_apply, Fin.ext_iff]
  have hBm : B m = C_osc := by
    ext i j
    have hi : i.val < 28 := by have := i.isLt; dsimp [m, ell] at *; omega
    have hj : j.val < 28 := by have := j.isLt; dsimp [m, ell] at *; omega
    rw [B, show P m = 1 from rfl, inv_one, Matrix.mul_one, hcol_f (slowRows m * Λ m) i j,
        hrow_s (Λ m) i ⟨28 + j.val, by omega⟩]
    change blk2 (C_osc - 1) C_osc D_osc D_osc ⟨i.val, by omega⟩ ⟨28 + j.val, by omega⟩ = _
    simp [blk2, hi, show ¬(28 + j.val < 28) by omega, show 28 + j.val - 28 = j.val by omega]
  have hCm : C m = D_osc := by
    ext i j
    have hi : i.val < 28 := by have := i.isLt; dsimp [m, ell] at *; omega
    have hj : j.val < 28 := by have := j.isLt; dsimp [m, ell] at *; omega
    rw [C, show P m = 1 from rfl, inv_one, Matrix.mul_one, hcol_s (fastRows m * Λ m) i j,
        hrow_f (Λ m) i ⟨j.val, by omega⟩]
    change blk2 (C_osc - 1) C_osc D_osc D_osc ⟨28 + i.val, by omega⟩ ⟨j.val, by omega⟩ = _
    simp [blk2, show ¬(28 + i.val < 28) by omega, hj, show 28 + i.val - 28 = i.val by omega]
  have hDm : D m = D_osc := by
    ext i j
    have hi : i.val < 28 := by have := i.isLt; dsimp [m, ell] at *; omega
    have hj : j.val < 28 := by have := j.isLt; dsimp [m, ell] at *; omega
    rw [D, show P m = 1 from rfl, inv_one, Matrix.mul_one, hcol_f (fastRows m * Λ m) i j,
        hrow_f (Λ m) i ⟨28 + j.val, by omega⟩]
    change blk2 (C_osc - 1) C_osc D_osc D_osc ⟨28 + i.val, by omega⟩ ⟨28 + j.val, by omega⟩ = _
    simp [blk2, show ¬(28 + i.val < 28) by omega, show ¬(28 + j.val < 28) by omega,
      show 28 + i.val - 28 = i.val by omega, show 28 + j.val - 28 = j.val by omega]
  have hDinv : (D m)⁻¹ * C m = 1 := by
    rw [hDm, hCm]; exact Matrix.nonsing_inv_mul D_osc D_osc_isUnit
  have hMm : M m = -1 := by
    rw [M, hAm, hBm, Matrix.mul_assoc, hDinv, Matrix.mul_one]
    ext i j; simp
  have hJ_ent : ∀ (r : Fin 56) (c : Fin (ell m)),
      J m r c = (if r.val = c.val then 1 else 0) - (if r.val = 28 + c.val then 1 else 0) := by
    intro r c
    have hc : c.val < 28 := by have := c.isLt; dsimp [m, ell] at *; omega
    change ((P m)⁻¹ * ((slowRows m).transpose - (fastRows m).transpose * (D m)⁻¹ * C m)) r c = _
    rw [show P m = 1 from rfl, inv_one, Matrix.one_mul, Matrix.mul_assoc, hDinv, Matrix.mul_one,
        Matrix.sub_apply]
    congr 1
    · rw [Matrix.transpose_apply, slowRows, Matrix.submatrix_apply, Matrix.one_apply]
      by_cases h : r.val = c.val
      · simp [show Fin.castLE (Nat.le_of_lt_succ m.1.isLt) c = r from Fin.ext h.symm, h]
      · simp [show Fin.castLE (Nat.le_of_lt_succ m.1.isLt) c ≠ r from fun he => h (by have := congrArg Fin.val he; dsimp at this; exact this.symm), h]
    · rw [Matrix.transpose_apply, fastRows, Matrix.submatrix_apply, Matrix.one_apply]
      by_cases h : r.val = 28 + c.val
      · simp [show (⟨ell m + c.val, fastRows._proof_2 m c⟩ : Fin 56) = r from Fin.ext (by dsimp [m, ell]; omega), h]
      · simp [show (⟨ell m + c.val, fastRows._proof_2 m c⟩ : Fin 56) ≠ r from fun he =>
          h (by have := congrArg Fin.val he; dsimp [m, ell] at this; exact this.symm), h]
  have hRJm : R m * J m = 0 := by
    ext r c
    have hc : c.val < 28 := by have := c.isLt; dsimp [m, ell] at *; omega
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp_rw [hJ_ent, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
    have hs1 : (∑ l : Fin 56, if l.val = c.val then R m r l else 0) = R m r ⟨c.val, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨c.val, by omega⟩]
      · simp
      · intro l _ hl; exact if_neg (fun he => hl (Fin.ext he))
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 : (∑ l : Fin 56, if l.val = 28 + c.val then R m r l else 0) = R m r ⟨28 + c.val, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨28 + c.val, by omega⟩]
      · simp
      · intro l _ hl; exact if_neg (fun he => hl (Fin.ext he))
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs1, hs2, sub_eq_zero]
    change mkReset Q r ⟨c.val, by omega⟩ = mkReset Q r ⟨28 + c.val, by omega⟩
    simp only [mkReset, blk2, Matrix.of_apply, hc, show ¬(28 + c.val < 28) by omega,
      show 28 + c.val - 28 = c.val by omega, ↓reduceDIte]
    by_cases hr : r.val < 28 <;> simp [hr]
  have hRproj : R m * proj m = 0 := by
    simp [proj, ← Matrix.mul_assoc, hRJm]
  have hFm : F m = blk2 0 0 D_osc D_osc := by
    ext i j
    rw [F, show P m = 1 from rfl, inv_one, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hrow_f]
    by_cases hi : i.val < 28
    · have hzero : ∑ k : Fin (56 - ell m), (fastRows m).transpose i k *
          Λ m ⟨28 + k.val, by have := k.isLt; dsimp [m, ell] at *; omega⟩ j = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have hne : (⟨ell m + k.val, fastRows._proof_2 m k⟩ : Fin 56) ≠ i := fun he => by
            have := congrArg Fin.val he; dsimp [m, ell] at this; omega
          simp [fastRows, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply, hne]
      rw [hzero]; simp [blk2, hi]
    · rw [Finset.sum_eq_single ⟨i.val - 28, by dsimp [m, ell]; omega⟩]
      · have heq_i : (⟨28 + (i.val - 28), by omega⟩ : Fin 56) = i := Fin.ext (by dsimp; omega)
        simp only [fastRows, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply,
          show (⟨ell m + (i.val - 28), fastRows._proof_2 m ⟨i.val - 28, by dsimp [m, ell]; omega⟩⟩ : Fin 56) = i from
            Fin.ext (by dsimp [m, ell]; omega), id_eq, ↓reduceIte, one_mul, heq_i]
        change Λ_osc i j = blk2 0 0 D_osc D_osc i j
        simp [Λ_osc, blk2, hi]
      · intro k _ hk
        have hne : (⟨ell m + k.val, fastRows._proof_2 m k⟩ : Fin 56) ≠ i := fun he =>
          hk (Fin.ext (by have := congrArg Fin.val he; dsimp [m, ell] at this ⊢; omega))
        simp [fastRows, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hGm : G m = blk2 (C_osc - 1) C_osc 0 0 := by
    ext i j
    rw [G, show P m = 1 from rfl, inv_one, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hrow_s]
    by_cases hi : i.val < 28
    · rw [Finset.sum_eq_single ⟨i.val, by dsimp [m, ell]; omega⟩]
      · simp only [slowRows, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply,
          show Fin.castLE (Nat.le_of_lt_succ m.1.isLt) ⟨i.val, by dsimp [m, ell]; omega⟩ = i from
            Fin.ext rfl, id_eq, ↓reduceIte, one_mul]
        change Λ_osc i j = blk2 (C_osc - 1) C_osc 0 0 i j
        simp [Λ_osc, blk2, hi]
      · intro k _ hk
        have hne : Fin.castLE (Nat.le_of_lt_succ m.1.isLt) k ≠ i := fun he =>
          hk (Fin.ext (by simpa using congrArg Fin.val he))
        simp [slowRows, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hzero : ∑ k : Fin (ell m), (slowRows m).transpose i k *
          Λ m ⟨k.val, by have := k.isLt; dsimp [m, ell] at *; omega⟩ j = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have hne : Fin.castLE (Nat.le_of_lt_succ m.1.isLt) k ≠ i := fun he => by
            have := congrArg Fin.val he; dsimp [m, ell] at *; omega
          simp [slowRows, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply, hne]
      rw [hzero]; simp [blk2, hi]
  exact ⟨rfl, rfl, hrat1, hrat_Λ, hrat_R,
    by show mkReset Q * mkReset Q = mkReset Q; rw [mkReset_mul, hQ_idem],
    hRproj, hMm, hRJm, hFm, hGm⟩

lemma model_K_osc : Model K_osc := by
  have hD_gen : ∀ Q : Mat 14, D (⟨28, by omega⟩, (1 : Mat 56), Λ_osc, mkReset Q) = D_osc := by
    intro Q
    let m : Mode 56 := (⟨28, by omega⟩, 1, Λ_osc, mkReset Q)
    ext i j
    have hilt : i.val < 28 := by have := i.isLt; dsimp [m, ell] at *; omega
    have hjlt : j.val < 28 := by have := j.isLt; dsimp [m, ell] at *; omega
    rw [D, show P m = 1 from rfl, inv_one, Matrix.mul_one, Matrix.mul_apply]
    have hstep : ∀ k : Fin 56, (fastRows m * Λ m) i k = Λ_osc ⟨28 + i.val, by omega⟩ k := by
      intro k
      rw [show Λ m = Λ_osc from rfl, Matrix.mul_apply, Finset.sum_eq_single ⟨28 + i.val, by omega⟩]
      · simp [fastRows, Matrix.submatrix_apply, Matrix.one_apply,
          show (⟨ell m + i.val, fastRows._proof_2 m i⟩ : Fin 56) = ⟨28 + i.val, by omega⟩ from
            Fin.ext (by dsimp [m, ell])]
      · intro l _ hl
        have hne : (⟨ell m + i.val, fastRows._proof_2 m i⟩ : Fin 56) ≠ l := fun he =>
          hl (Fin.ext (by have := congrArg Fin.val he.symm; dsimp [m, ell] at *; omega))
        simp [fastRows, Matrix.submatrix_apply, Matrix.one_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_eq : ∑ x : Fin 56, (fastRows m * Λ m) i x * (fastRows m)ᵀ x j =
        ∑ x : Fin 56, Λ_osc ⟨28 + i.val, by omega⟩ x * (fastRows m)ᵀ x j :=
      Finset.sum_congr rfl fun x _ => by rw [hstep x]
    rw [hsum_eq]
    rw [Finset.sum_eq_single ⟨28 + j.val, by omega⟩]
    · simp only [fastRows, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply,
        show (⟨ell m + j.val, fastRows._proof_2 m j⟩ : Fin 56) = ⟨28 + j.val, by omega⟩ from
          Fin.ext (by dsimp [m, ell]), id_eq, ↓reduceIte, mul_one]
      change blk2 (C_osc - 1) C_osc D_osc D_osc ⟨28 + i.val, by omega⟩ ⟨28 + j.val, by omega⟩ = D_osc i j
      simp [blk2, show ¬(28 + i.val < 28) by omega, show ¬(28 + j.val < 28) by omega,
        show 28 + i.val - 28 = i.val by omega, show 28 + j.val - 28 = j.val by omega]
    · intro l _ hl
      have hne : (⟨ell m + j.val, fastRows._proof_2 m j⟩ : Fin 56) ≠ l := fun he =>
        hl (Fin.ext (by have := congrArg Fin.val he.symm; dsimp [m, ell] at *; omega))
      simp [fastRows, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨by omega, ⟨mode0, Set.mem_insert _ _⟩,
    (Set.finite_singleton mode1 |>.insert mode0).isCompact, fun i hi => ?_⟩
  rcases hi with rfl | rfl
  · exact ⟨by decide, by decide, by show (1 : Mat 56).det ≠ 0; simp,
      by rw [show D mode0 = D_osc from hD_gen 1]; exact D_osc_hurwitz⟩
  · exact ⟨by decide, by decide, by show (1 : Mat 56).det ≠ 0; simp,
      by rw [show D mode1 = D_osc from hD_gen Q_aux]; exact D_osc_hurwitz⟩

lemma finite_resets_K_osc : (Submonoid.closure (R '' K_osc) : Set (Mat 56)).Finite := by
  have hsub : (Submonoid.closure (R '' K_osc) : Set (Mat 56)) ⊆ {1, R₀_osc, R₁_osc} := by
    intro X hX
    induction hX using Submonoid.closure_induction with
    | mem y hy =>
      rcases hy with ⟨i, hi, rfl⟩
      rcases hi with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    | one => exact Or.inl rfl
    | mul a b _ _ iha ihb =>
      rcases iha with rfl | rfl | rfl <;> rcases ihb with rfl | rfl | rfl
      · exact Or.inl (mul_one 1)
      · exact Or.inr (Or.inl (one_mul _))
      · exact Or.inr (Or.inr (one_mul _))
      · exact Or.inr (Or.inl (mul_one _))
      · exact Or.inr (Or.inl (by simp [R₀_osc, mkReset_mul]))
      · exact Or.inr (Or.inr (by simp [R₀_osc, R₁_osc, mkReset_mul]))
      · exact Or.inr (Or.inr (mul_one _))
      · exact Or.inr (Or.inr (by simp [R₀_osc, R₁_osc, mkReset_mul]))
      · exact Or.inr (Or.inr (by simp [R₁_osc, mkReset_mul, Q_aux_idem]))
  exact ((Set.finite_singleton R₁_osc).insert R₀_osc |>.insert 1).subset hsub

lemma bar_tilde_K_osc : bar K_osc = -1 ∧ tilde K_osc = -1 := by
  have hrat1 : RationalEntries (1 : Mat 14) := fun i j => by
    by_cases h : i = j
    · subst h; exact ⟨1, by simp [Matrix.one_apply]⟩
    · exact ⟨0, by simp [Matrix.one_apply, h]⟩
  have h0 := model_props_mode 1 hrat1 (mul_one 1)
  have h1 := model_props_mode Q_aux rationalEntries_Q_aux Q_aux_idem
  have hRJ_zero : ∀ j : K_osc, R j.val * J j.val = 0 := fun ⟨j, hj⟩ => by
    rcases hj with rfl | rfl
    · exact h0.2.2.2.2.2.2.2.2.1
    · exact h1.2.2.2.2.2.2.2.2.1
  have hM_eq : ∀ j : K_osc, M j.val = -1 := fun ⟨j, hj⟩ => by
    rcases hj with rfl | rfl
    · exact h0.2.2.2.2.2.2.2.1
    · exact h1.2.2.2.2.2.2.2.1
  have hslow_eq : ∀ (T : Set (Mat 56)) (t : ℝ), 0 ≤ t →
      slowWorst K_osc T t = ENNReal.ofReal (Real.exp (-t)) := fun T t ht => by
    apply le_antisymm
    · refine iSup_le fun i => iSup_le fun j => iSup_le fun X => iSup_le fun v =>
        iSup_le fun hred => iSup_le fun hvt => ?_
      cases hred with
      | start =>
        have hM := hM_eq i
        haveI : NeZero (ell i.val) := ⟨by
          rcases i.property with hi | hi <;> rw [hi] <;> decide⟩
        have hnorm : ‖exp ((t - 0) • M i.val) * (1 : Rect (ell i.val) (ell i.val))‖ = Real.exp (-t) := by
          rw [sub_zero, hM, Matrix.mul_one]
          have : t • (-1 : Mat (ell i.val)) = (-t) • (1 : Mat (ell i.val)) := by
            ext a b; simp [Matrix.smul_apply]
          rw [this]
          have hexp1 : exp ((-t) • (1 : Mat (ell i.val))) = Real.exp (-t) • 1 := by
            have h := mat_exp_eq_of_ode ((-t) • (1 : Mat (ell i.val)))
              (fun u => Real.exp (-t * u) • (1 : Mat (ell i.val))) (by simp) (fun u => by
                have hd : HasDerivAt (fun s : ℝ => Real.exp (-t * s)) (-t * Real.exp (-t * u)) u := by
                  simpa [Function.comp_def, mul_comm] using
                    (Real.hasDerivAt_exp (-t * u)).comp u ((hasDerivAt_id u).const_mul (-t))
                have hsm := hd.smul_const (1 : Mat (ell i.val))
                refine hsm.congr_deriv ?_
                rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]) 1
            simpa using h.symm
          rw [hexp1, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, mul_one]
        rw [hnorm]
      | @mark j' t' X' prev _ s hs W hW =>
        have h0' : q j.val * W * R j'.val * J j'.val * exp (s • M j'.val) * X' = 0 := by
          rw [show q j.val * W * R j'.val * J j'.val * exp (s • M j'.val) * X' =
              q j.val * W * (R j'.val * J j'.val) * (exp (s • M j'.val) * X') by
            simp only [Matrix.mul_assoc], hRJ_zero j', Matrix.mul_zero, Matrix.zero_mul]
        rw [h0', Matrix.mul_zero, norm_zero, ENNReal.ofReal_zero]
        exact bot_le
    · let i₀ : K_osc := ⟨mode0, Set.mem_insert _ _⟩
      refine le_iSup_of_le i₀ (le_iSup_of_le i₀ (le_iSup_of_le 1
        (le_iSup_of_le 0 (le_iSup_of_le Reduced.start (le_iSup_of_le ht ?_)))))
      have hM : M mode0 = -1 := h0.2.2.2.2.2.2.2.1
      rw [sub_zero, hM, Matrix.mul_one]
      have hsc : t • (-1 : Mat (ell mode0)) = (-t) • (1 : Mat (ell mode0)) := by
        ext a b; simp [Matrix.smul_apply]
      haveI : NeZero (ell mode0) := ⟨by change (28 : ℕ) ≠ 0; norm_num⟩
      have hexp1 : exp ((-t) • (1 : Mat (ell mode0))) = Real.exp (-t) • 1 := by
        have h := mat_exp_eq_of_ode ((-t) • (1 : Mat (ell mode0)))
          (fun u => Real.exp (-t * u) • (1 : Mat (ell mode0))) (by simp) (fun u => by
            have hd : HasDerivAt (fun s : ℝ => Real.exp (-t * s)) (-t * Real.exp (-t * u)) u := by
              simpa [Function.comp_def, mul_comm] using
                (Real.hasDerivAt_exp (-t * u)).comp u ((hasDerivAt_id u).const_mul (-t))
            have hsm := hd.smul_const (1 : Mat (ell mode0))
            refine hsm.congr_deriv ?_
            rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]) 1
        simpa using h.symm
      rw [hsc, hexp1, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, mul_one]
  have hgrowth_exp : ∀ T : Set (Mat 56), growth (slowWorst K_osc T) = -1 := fun T => by
    unfold growth
    have hev : (fun t : ℝ => (slowWorst K_osc T t).log / (t : EReal)) =ᶠ[atTop] fun _ => (-1 : EReal) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [hslow_eq T t ht.le, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
        show ((-t : ℝ) : EReal) / (t : EReal) = ((-t / t : ℝ) : EReal) by rfl,
        neg_div_self ht.ne']
      rfl
    rw [limsup_congr hev, limsup_const]
  exact ⟨hgrowth_exp {1}, hgrowth_exp (fastSet K_osc)⟩

/-! ### `(y, z)` conjugation and variation-of-constants estimate (eq. (3.10)) -/

def T_yz : Mat 56 := blk2 (m := 28) 1 0 1 1
def T_yz_inv : Mat 56 := blk2 (m := 28) 1 0 (-1) 1

lemma T_yz_mul_inv : T_yz * T_yz_inv = 1 := by
  rw [T_yz, T_yz_inv, blk2_mul (m := 28)]; simp [blk2_one (m := 28)]

lemma T_yz_inv_mul : T_yz_inv * T_yz = 1 := by
  rw [T_yz, T_yz_inv, blk2_mul (m := 28)]; simp [blk2_one (m := 28)]

def I_diag : Rect 56 14 := Matrix.of fun i j =>
  if 28 ≤ i.val ∧ j.val = i.val % 14 then 1 else 0

def P_z2 : Rect 14 56 := Matrix.of fun i j =>
  if 42 ≤ j.val ∧ i.val = j.val - 42 then 1 else 0

lemma P_z2_mul_I_diag : P_z2 * I_diag = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨42 + i.val, by omega⟩]
  · have h1 : P_z2 i ⟨42 + i.val, by omega⟩ = 1 := by
      simp [P_z2, show 42 ≤ 42 + i.val by omega]
    have h2 : I_diag ⟨42 + i.val, by omega⟩ j = if j.val = i.val then 1 else 0 := by
      simp [I_diag, show 28 ≤ 42 + i.val by omega, show (42 + i.val) % 14 = i.val by omega]
    rw [h1, h2, one_mul]
    by_cases h : i = j
    · subst h; simp
    · simp [h, show j.val ≠ i.val from fun he => h (Fin.ext he.symm)]
  · intro k _ hk
    simp only [P_z2, Matrix.of_apply]
    have : ¬(42 ≤ k.val ∧ i.val = k.val - 42) := fun ⟨h1, h2⟩ =>
      hk (Fin.ext (by dsimp; omega))
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma norm_I_diag_le : ‖I_diag‖ ≤ Real.sqrt 2 := by
  refine rect_opNorm_le_of_sq I_diag (Real.sqrt_nonneg 2) fun v => ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [sum_fin_double (m := 28)]
  have h1 : ∑ i : Fin 28, (∑ j : Fin 14, I_diag ⟨i.val, by omega⟩ j * v.ofLp j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have : ∑ j : Fin 14, I_diag ⟨i.val, by omega⟩ j * v.ofLp j = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [I_diag, show ¬(28 ≤ i.val) by omega]
      simp [this]
  rw [h1, zero_add, sum_fin_double (m := 14)]
  have h2 : ∑ i : Fin 14, (∑ j : Fin 14, I_diag ⟨28 + i.val, by omega⟩ j * v.ofLp j) ^ 2 =
      ∑ i : Fin 14, v.ofLp i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [I_diag, show (28 + i.val) % 14 = i.val by omega]
      · intro j _ hj; simp [I_diag, show (28 + i.val) % 14 = i.val by omega,
          show j.val ≠ i.val from fun he => hj (Fin.ext he)]
      · intro h; exact absurd (Finset.mem_univ i) h
  have h3 : ∑ i : Fin 14, (∑ j : Fin 14, I_diag ⟨28 + (14 + i.val), by omega⟩ j * v.ofLp j) ^ 2 =
      ∑ i : Fin 14, v.ofLp i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [I_diag, show (28 + (14 + i.val)) % 14 = i.val by omega]
      · intro j _ hj; simp [I_diag, show (28 + (14 + i.val)) % 14 = i.val by omega,
          show j.val ≠ i.val from fun he => hj (Fin.ext he)]
      · intro h; exact absurd (Finset.mem_univ i) h
  rw [h2, h3]; linarith

lemma norm_P_z2_le : ‖P_z2‖ ≤ 1 := by
  refine rect_opNorm_le_of_sq P_z2 zero_le_one fun x => ?_
  rw [one_mul, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have h1 : ∑ i : Fin 14, (∑ j : Fin 56, P_z2 i j * x.ofLp j) ^ 2 =
      ∑ i : Fin 14, x.ofLp ⟨42 + i.val, by omega⟩ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      congr 1
      rw [Finset.sum_eq_single ⟨42 + i.val, by omega⟩]
      · simp [P_z2]
      · intro k _ hk
        have : ¬(42 ≤ k.val ∧ i.val = k.val - 42) := fun ⟨a, b⟩ => hk (Fin.ext (by dsimp; omega))
        simp [P_z2, this]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, sum_fin_double (m := 28), sum_fin_double (m := 14) (fun k => x.ofLp ⟨28 + k.val, by omega⟩ ^ 2)]
  have hnn1 : 0 ≤ ∑ k : Fin 28, x.ofLp ⟨k.val, by omega⟩ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn2 : 0 ≤ ∑ k : Fin 14, x.ofLp ⟨28 + k.val, by omega⟩ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsame : ∑ i : Fin 14, x.ofLp ⟨42 + i.val, by omega⟩ ^ 2 =
      ∑ k : Fin 14, x.ofLp ⟨28 + (14 + k.val), by omega⟩ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      have hi : (⟨42 + i.val, by omega⟩ : Fin 56) = ⟨28 + (14 + i.val), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hi]
  rw [hsame]; linarith

lemma norm_T_yz_le : ‖T_yz‖ ≤ 2 := by
  refine rect_opNorm_le_of_sq T_yz (by norm_num) fun x => ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, sum_fin_double (m := 28), sum_fin_double (m := 28)]
  simp only [Real.norm_eq_abs, sq_abs]
  have hs1 : ∑ i : Fin 28, (∑ j : Fin 56, T_yz ⟨i.val, by omega⟩ j * x.ofLp j) ^ 2 =
      ∑ i : Fin 28, x.ofLp ⟨i.val, by omega⟩ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      congr 1; rw [sum_fin_double (m := 28)]
      have h0 : ∑ k : Fin 28, T_yz ⟨i.val, by omega⟩ ⟨28 + k.val, by omega⟩ * x.ofLp ⟨28 + k.val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [T_yz, blk2, i.isLt, show ¬(28 + k.val < 28) by omega]
      rw [h0, add_zero, Finset.sum_eq_single i]
      · simp [T_yz, blk2, i.isLt, Matrix.one_apply]
      · intro k _ hk; simp [T_yz, blk2, i.isLt, k.isLt, Matrix.one_apply, show i.val ≠ k.val from fun he => hk (Fin.ext he.symm)]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hs2 : ∑ i : Fin 28, (∑ j : Fin 56, T_yz ⟨28 + i.val, by omega⟩ j * x.ofLp j) ^ 2 =
      ∑ i : Fin 28, (x.ofLp ⟨i.val, by omega⟩ + x.ofLp ⟨28 + i.val, by omega⟩) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      congr 1; rw [sum_fin_double (m := 28)]; congr 1
      · rw [Finset.sum_eq_single i]
        · simp [T_yz, blk2, show ¬(28 + i.val < 28) by omega, i.isLt, Matrix.one_apply]
        · intro k _ hk; simp [T_yz, blk2, show ¬(28 + i.val < 28) by omega, k.isLt, Matrix.one_apply, show i.val ≠ k.val from fun he => hk (Fin.ext he.symm)]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [Finset.sum_eq_single i]
        · simp [T_yz, blk2, show ¬(28 + i.val < 28) by omega, Matrix.one_apply]
        · intro k _ hk; simp [T_yz, blk2, show ¬(28 + i.val < 28) by omega,
            show ¬(28 + k.val < 28) by omega, show 28 + k.val - 28 = k.val by omega, Matrix.one_apply, show i.val ≠ k.val from fun he => hk (Fin.ext he.symm)]
        · intro h; exact absurd (Finset.mem_univ i) h
  rw [hs1, hs2]
  have hle : ∑ i : Fin 28, (x.ofLp ⟨i.val, by omega⟩ + x.ofLp ⟨28 + i.val, by omega⟩) ^ 2 ≤
      2 * (∑ i : Fin 28, x.ofLp ⟨i.val, by omega⟩ ^ 2 + ∑ i : Fin 28, x.ofLp ⟨28 + i.val, by omega⟩ ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x.ofLp ⟨i.val, by omega⟩ - x.ofLp ⟨28 + i.val, by omega⟩)]
  have hnn1 : 0 ≤ ∑ i : Fin 28, x.ofLp ⟨i.val, by omega⟩ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn2 : 0 ≤ ∑ i : Fin 28, x.ofLp ⟨28 + i.val, by omega⟩ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma norm_T_yz_inv_le : ‖T_yz_inv‖ ≤ 2 := by
  refine rect_opNorm_le_of_sq T_yz_inv (by norm_num) fun x => ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, sum_fin_double (m := 28), sum_fin_double (m := 28)]
  simp only [Real.norm_eq_abs, sq_abs]
  have hs1 : ∑ i : Fin 28, (∑ j : Fin 56, T_yz_inv ⟨i.val, by omega⟩ j * x.ofLp j) ^ 2 =
      ∑ i : Fin 28, x.ofLp ⟨i.val, by omega⟩ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      congr 1; rw [sum_fin_double (m := 28)]
      have h0 : ∑ k : Fin 28, T_yz_inv ⟨i.val, by omega⟩ ⟨28 + k.val, by omega⟩ * x.ofLp ⟨28 + k.val, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [T_yz_inv, blk2, i.isLt, show ¬(28 + k.val < 28) by omega]
      rw [h0, add_zero, Finset.sum_eq_single i]
      · simp [T_yz_inv, blk2, i.isLt, Matrix.one_apply]
      · intro k _ hk; simp [T_yz_inv, blk2, i.isLt, k.isLt, Matrix.one_apply, show i.val ≠ k.val from fun he => hk (Fin.ext he.symm)]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hs2 : ∑ i : Fin 28, (∑ j : Fin 56, T_yz_inv ⟨28 + i.val, by omega⟩ j * x.ofLp j) ^ 2 =
      ∑ i : Fin 28, (-x.ofLp ⟨i.val, by omega⟩ + x.ofLp ⟨28 + i.val, by omega⟩) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      congr 1; rw [sum_fin_double (m := 28)]; congr 1
      · rw [Finset.sum_eq_single i]
        · simp [T_yz_inv, blk2, show ¬(28 + i.val < 28) by omega, i.isLt, Matrix.one_apply]
        · intro k _ hk; simp [T_yz_inv, blk2, show ¬(28 + i.val < 28) by omega, k.isLt, Matrix.one_apply, show i.val ≠ k.val from fun he => hk (Fin.ext he.symm)]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [Finset.sum_eq_single i]
        · simp [T_yz_inv, blk2, show ¬(28 + i.val < 28) by omega, Matrix.one_apply]
        · intro k _ hk; simp [T_yz_inv, blk2, show ¬(28 + i.val < 28) by omega,
            show ¬(28 + k.val < 28) by omega, show 28 + k.val - 28 = k.val by omega, Matrix.one_apply, show i.val ≠ k.val from fun he => hk (Fin.ext he.symm)]
        · intro h; exact absurd (Finset.mem_univ i) h
  rw [hs1, hs2]
  have hle : ∑ i : Fin 28, (-x.ofLp ⟨i.val, by omega⟩ + x.ofLp ⟨28 + i.val, by omega⟩) ^ 2 ≤
      2 * (∑ i : Fin 28, x.ofLp ⟨i.val, by omega⟩ ^ 2 + ∑ i : Fin 28, x.ofLp ⟨28 + i.val, by omega⟩ ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x.ofLp ⟨i.val, by omega⟩ + x.ofLp ⟨28 + i.val, by omega⟩)]
  have hnn1 : 0 ≤ ∑ i : Fin 28, x.ofLp ⟨i.val, by omega⟩ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn2 : 0 ≤ ∑ i : Fin 28, x.ofLp ⟨28 + i.val, by omega⟩ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma T_yz_conj_mkReset (Q : Mat 14) :
    T_yz * mkReset Q * T_yz_inv = I_diag * Q * P_z2 := by
  have hl : T_yz * mkReset Q * T_yz_inv = blk2 (m := 28) 0 0 0 (blk2 0 Q 0 Q) := by
    rw [T_yz, T_yz_inv, mkReset, blk2_mul (m := 28), blk2_mul (m := 28)]
    simp [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  rw [hl]
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val < 28
  · have hL : (blk2 (0 : Mat 28) 0 0 (blk2 0 Q 0 Q)) i j = 0 := by simp [blk2, hi]
    have hR : (∑ k : Fin 14, (I_diag * Q) i k * P_z2 k j) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have : (I_diag * Q) i k = 0 := by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun l _ => by simp [I_diag, show ¬(28 ≤ i.val) by omega]
        simp [this]
    rw [hL, hR]
  · by_cases hj : 42 ≤ j.val
    · have hL : (blk2 (0 : Mat 28) 0 0 (blk2 0 Q 0 Q)) i j =
          Q ⟨i.val % 14, by omega⟩ ⟨j.val - 42, by omega⟩ := by
        simp only [blk2, Matrix.of_apply, hi, show ¬(j.val < 28) by omega,
          show ¬(j.val - 28 < 14) by omega, ↓reduceDIte, show j.val - 28 - 14 = j.val - 42 by omega]
        by_cases hi42 : i.val - 28 < 14
        · simp [hi42, show i.val % 14 = i.val - 28 by omega]
        · simp [hi42, show i.val % 14 = i.val - 28 - 14 by omega]
      rw [hL, Finset.sum_eq_single ⟨j.val - 42, by omega⟩]
      · have hP : P_z2 ⟨j.val - 42, by omega⟩ j = 1 := by simp [P_z2, hj]
        have hIQ : (I_diag * Q) i ⟨j.val - 42, by omega⟩ =
            Q ⟨i.val % 14, by omega⟩ ⟨j.val - 42, by omega⟩ := by
          rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.val % 14, by omega⟩]
          · simp [I_diag, show 28 ≤ i.val by omega]
          · intro l _ hl; simp [I_diag, show 28 ≤ i.val by omega,
              show l.val ≠ i.val % 14 from fun he => hl (Fin.ext he)]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hP, hIQ, mul_one]
      · intro k _ hk; simp [P_z2, hj, show k.val ≠ j.val - 42 from fun he => hk (Fin.ext he)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hL : (blk2 (0 : Mat 28) 0 0 (blk2 0 Q 0 Q)) i j = 0 := by
        simp only [blk2, Matrix.of_apply, hi, ↓reduceDIte]
        by_cases hj28 : j.val < 28
        · simp [hj28]
        · simp [hj28, show j.val - 28 < 14 by omega]
      have hR : (∑ k : Fin 14, (I_diag * Q) i k * P_z2 k j) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [P_z2, hj]
      rw [hL, hR]

/-! ### Coupled `(y, z)` generator, kernels, and variation-of-constants estimate (3.10) -/

def A_yz (ε : ℝ) : Mat 56 := blk2 (-ε • 1) (ε • C_osc) (-ε • 1) (D_osc + ε • C_osc)
def Ψ_yz (ε s : ℝ) : Mat 56 := exp (s • A_yz ε)
def T_osc (ε s : ℝ) : Mat 14 := P_z2 * Ψ_yz ε s * I_diag

lemma T_yz_conj_gen (ε : ℝ) :
    T_yz * (blk2 0 0 D_osc D_osc + ε • blk2 (C_osc - 1) C_osc 0 0) * T_yz_inv = A_yz ε := by
  rw [T_yz, T_yz_inv, A_yz, blk2_smul (m := 28), blk2_add (m := 28),
    blk2_mul (m := 28), blk2_mul (m := 28)]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one,
    add_zero, zero_add, Matrix.mul_neg, smul_zero]
  congr 1 <;> (ext i j; simp [smul_sub]; ring)

lemma T_yz_conj_exp (ε s : ℝ) :
    T_yz * exp (s • (blk2 0 0 D_osc D_osc + ε • blk2 (C_osc - 1) C_osc 0 0)) * T_yz_inv =
      Ψ_yz ε s := by
  let H : Mat 56 := blk2 0 0 D_osc D_osc + ε • blk2 (C_osc - 1) C_osc 0 0
  have hd : ∀ t : ℝ, HasDerivAt
      (fun u => T_yz * exp (u • H) * T_yz_inv)
      (A_yz ε * (T_yz * exp (t • H) * T_yz_inv)) t := fun t => by
    have h1 := ((hasDerivAt_exp_smul_left H t).const_mul T_yz).mul_const T_yz_inv
    refine h1.congr_deriv ?_
    rw [← T_yz_conj_gen ε]
    have hmul : T_yz * H * T_yz_inv * (T_yz * exp (t • H) * T_yz_inv) = T_yz * (H * exp (t • H)) * T_yz_inv := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T_yz_inv T_yz _, T_yz_inv_mul, Matrix.one_mul]
    exact hmul.symm
  exact mat_exp_eq_of_ode (A_yz ε) _ (by simp [T_yz_mul_inv]) hd s

lemma kernel_sup_le {t : ℝ} (ht : 0 ≤ t) : (1 + t) * Real.exp (-t / 2) ≤ 2 := by
  have h1 : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have h2 : 1 + t ≤ 2 * Real.exp (t / 2) := by linarith
  calc (1 + t) * Real.exp (-t / 2)
      ≤ (2 * Real.exp (t / 2)) * Real.exp (-t / 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 2 := by rw [mul_assoc, ← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero, mul_one]

lemma kernel_integral_le {s : ℝ} (hs : 0 ≤ s) :
    ∫ u in (0 : ℝ)..s, (1 + (s - u)) * Real.exp (-(s - u) / 2) ≤ 6 := by
  let g : ℝ → ℝ := fun u => 2 * (3 + (s - u)) * Real.exp (-(s - u) / 2)
  have hg : ∀ u ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt g ((1 + (s - u)) * Real.exp (-(s - u) / 2)) u := fun u _ => by
    have ha : HasDerivAt (fun t : ℝ => 2 * (3 + (s - t))) (-2) u := by
      have := ((hasDerivAt_id u).const_sub s).const_add 3 |>.const_mul 2
      simpa using this
    have hb : HasDerivAt (fun t : ℝ => Real.exp (-(s - t) / 2))
        ((1 / 2) * Real.exp (-(s - u) / 2)) u := by
      have hlin : HasDerivAt (fun t : ℝ => -(s - t) / 2) (1 / 2) u := by
        have := (((hasDerivAt_id u).const_sub s).neg).div_const 2
        simpa using this
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-(s - u) / 2)).comp u hlin
    convert ha.mul hb using 1; ring
  have hcont : Continuous (fun u : ℝ => (1 + (s - u)) * Real.exp (-(s - u) / 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg (hcont.intervalIntegrable 0 s)]
  simp only [g, sub_self, add_zero, neg_zero, zero_div, Real.exp_zero, mul_one, sub_zero]
  have hnn : 0 ≤ 2 * (3 + s) * Real.exp (-s / 2) := by positivity
  linarith

lemma exp_kernel_integral_le {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    ∫ u in (0 : ℝ)..s, Real.exp (-ε * (s - u) / 2) ≤ 2 / ε := by
  let g : ℝ → ℝ := fun u => (2 / ε) * Real.exp (-ε * (s - u) / 2)
  have hg : ∀ u ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt g (Real.exp (-ε * (s - u) / 2)) u := fun u _ => by
    have hlin : HasDerivAt (fun t : ℝ => -ε * (s - t) / 2) (ε / 2) u := by
      have := (((hasDerivAt_id u).const_sub s).const_mul (-ε)).div_const 2
      simpa using this
    have hb : HasDerivAt (fun t : ℝ => Real.exp (-ε * (s - t) / 2))
        ((ε / 2) * Real.exp (-ε * (s - u) / 2)) u := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (-ε * (s - u) / 2)).comp u hlin
    convert hb.const_mul (2 / ε) using 1; field_simp [hε.ne']
  have hcont : Continuous (fun u : ℝ => Real.exp (-ε * (s - u) / 2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg (hcont.intervalIntegrable 0 s)]
  simp only [g, sub_self, mul_zero, zero_div, Real.exp_zero, mul_one, sub_zero]
  have hnn : 0 ≤ (2 / ε) * Real.exp (-ε * s / 2) := by positivity
  linarith

/-- Split a vector in `ℝ⁵⁶` into top and bottom `ℝ²⁸` coordinates. -/
private def splitTop (x : EuclideanSpace ℝ (Fin 56)) : EuclideanSpace ℝ (Fin 28) :=
  WithLp.toLp 2 (fun i => x.ofLp ⟨i.val, by omega⟩)

private def splitBot (x : EuclideanSpace ℝ (Fin 56)) : EuclideanSpace ℝ (Fin 28) :=
  WithLp.toLp 2 (fun i => x.ofLp ⟨28 + i.val, by omega⟩)

private def splitTopCLM : EuclideanSpace ℝ (Fin 56) →L[ℝ] EuclideanSpace ℝ (Fin 28) :=
  LinearMap.toContinuousLinearMap
    { toFun := splitTop
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }

private def splitBotCLM : EuclideanSpace ℝ (Fin 56) →L[ℝ] EuclideanSpace ℝ (Fin 28) :=
  LinearMap.toContinuousLinearMap
    { toFun := splitBot
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }

private lemma split_mul_blk2 (A B C D : Mat 28) (x : EuclideanSpace ℝ (Fin 56)) :
    splitTop (toCLM (blk2 A B C D) x) = toCLM A (splitTop x) + toCLM B (splitBot x) ∧
    splitBot (toCLM (blk2 A B C D) x) = toCLM C (splitTop x) + toCLM D (splitBot x) := by
  constructor
  · ext i
    change ∑ j : Fin 56, blk2 A B C D ⟨i.val, by omega⟩ j * x.ofLp j =
      (∑ k : Fin 28, A i k * x.ofLp ⟨k.val, by omega⟩) +
      (∑ k : Fin 28, B i k * x.ofLp ⟨28 + k.val, by omega⟩)
    rw [sum_fin_double (m := 28)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_; simp [blk2, i.isLt, k.isLt]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [blk2, i.isLt, show ¬(28 + k.val < 28) by omega, show 28 + k.val - 28 = k.val by omega]
  · ext i
    change ∑ j : Fin 56, blk2 A B C D ⟨28 + i.val, by omega⟩ j * x.ofLp j =
      (∑ k : Fin 28, C i k * x.ofLp ⟨k.val, by omega⟩) +
      (∑ k : Fin 28, D i k * x.ofLp ⟨28 + k.val, by omega⟩)
    rw [sum_fin_double (m := 28)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [blk2, show ¬(28 + i.val < 28) by omega, show 28 + i.val - 28 = i.val by omega, k.isLt]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [blk2, show ¬(28 + i.val < 28) by omega, show 28 + i.val - 28 = i.val by omega,
        show ¬(28 + k.val < 28) by omega, show 28 + k.val - 28 = k.val by omega]

private lemma toCLM_neg {n : ℕ} (A : Mat n) : toCLM (-A) = -toCLM A := map_neg _ _

/-- Variation-of-constants integral equations for `(y, z)(s) = Ψ_yz ε s x₀`. -/
private lemma yz_voc (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin 56)) (s : ℝ) :
    let y : ℝ → EuclideanSpace ℝ (Fin 28) := fun u => splitTop (toCLM (Ψ_yz ε u) x₀)
    let z : ℝ → EuclideanSpace ℝ (Fin 28) := fun u => splitBot (toCLM (Ψ_yz ε u) x₀)
    y s = Real.exp (-ε * s) • y 0 +
        ε • ∫ u in (0 : ℝ)..s, Real.exp (-ε * (s - u)) • toCLM C_osc (z u) ∧
    z s = toCLM (exp (s • (D_osc + ε • C_osc))) (z 0) -
        ε • ∫ u in (0 : ℝ)..s, toCLM (exp ((s - u) • (D_osc + ε • C_osc))) (y u) := by
  intro y z
  let ev : Mat 56 →L[ℝ] EuclideanSpace ℝ (Fin 56) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 56)) x₀).comp
      (Matrix.toEuclideanCLM (n := Fin 56) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
  have hΨ_d : ∀ u : ℝ, HasDerivAt (fun t => toCLM (Ψ_yz ε t) x₀)
      (toCLM (A_yz ε) (toCLM (Ψ_yz ε u) x₀)) u := fun u => by
    have hd := ev.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_left (A_yz ε) u)
    refine hd.congr_deriv ?_
    change toCLM (A_yz ε * exp (u • A_yz ε)) x₀ = toCLM (A_yz ε) (toCLM (Ψ_yz ε u) x₀)
    rw [toCLM_mul, mul_apply_eq_comp]; rfl
  have hy_d : ∀ u : ℝ, HasDerivAt y (-(ε • y u) + ε • toCLM C_osc (z u)) u := fun u => by
    have hd := splitTopCLM.hasFDerivAt.comp_hasDerivAt u (hΨ_d u)
    refine hd.congr_deriv ?_
    change splitTop (toCLM (A_yz ε) (toCLM (Ψ_yz ε u) x₀)) = _
    unfold A_yz
    rw [(split_mul_blk2 _ _ _ _ _).1]
    rw [toCLM_smul, toCLM_one, toCLM_smul]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, neg_smul]
    rfl
  have hz_d : ∀ u : ℝ, HasDerivAt z (toCLM (D_osc + ε • C_osc) (z u) - ε • y u) u := fun u => by
    have hd := splitBotCLM.hasFDerivAt.comp_hasDerivAt u (hΨ_d u)
    refine hd.congr_deriv ?_
    change splitBot (toCLM (A_yz ε) (toCLM (Ψ_yz ε u) x₀)) = _
    unfold A_yz
    rw [(split_mul_blk2 _ _ _ _ _).2, toCLM_smul, toCLM_one]
    simp only [y, z, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, neg_smul,
      sub_eq_add_neg, add_comm]
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun u => (hy_d u).continuousAt
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun u => (hz_d u).continuousAt
  constructor
  · let F₁ : ℝ → EuclideanSpace ℝ (Fin 28) := fun u => Real.exp (ε * u) • y u
    have hF₁ : ∀ u ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt F₁ (ε • (Real.exp (ε * u) • toCLM C_osc (z u))) u := fun u _ => by
      have he : HasDerivAt (fun t : ℝ => Real.exp (ε * t)) (ε * Real.exp (ε * u)) u := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_exp (ε * u)).comp u ((hasDerivAt_id u).const_mul ε)
      refine (he.smul (hy_d u)).congr_deriv ?_
      simp only [smul_add, smul_neg, smul_smul, mul_comm (Real.exp (ε * u)) ε]
      abel
    have hci : Continuous (fun u : ℝ => ε • (Real.exp (ε * u) • toCLM C_osc (z u))) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        ((toCLM C_osc).continuous.comp hz_cont)).const_smul ε
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁ (hci.intervalIntegrable 0 s)
    simp only [F₁, mul_zero, Real.exp_zero, one_smul] at hftc
    have h1 : y s = Real.exp (-ε * s) • (y 0 + ∫ u in (0 : ℝ)..s,
        ε • (Real.exp (ε * u) • toCLM C_osc (z u))) := by
      rw [hftc, add_sub_cancel, smul_smul, ← Real.exp_add,
        show -ε * s + ε * s = 0 by ring, Real.exp_zero, one_smul]
    rw [h1, smul_add, intervalIntegral.integral_smul, smul_comm, ← intervalIntegral.integral_smul]
    congr 2; refine intervalIntegral.integral_congr fun u _ => ?_
    rw [smul_smul, ← Real.exp_add]; congr 2; ring
  · let M := D_osc + ε • C_osc
    let F₂ : ℝ → EuclideanSpace ℝ (Fin 28) := fun u => toCLM (exp ((s - u) • M)) (z u)
    have hF₂ : ∀ u ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt F₂ (-(ε • toCLM (exp ((s - u) • M)) (y u))) u := fun u _ => by
      have hm : HasDerivAt (fun t : ℝ => toCLM (exp ((s - t) • M)))
          (-(toCLM (exp ((s - u) • M) * M))) u := by
        have hlin : HasDerivAt (fun t : ℝ => s - t) (-1) u := (hasDerivAt_id u).const_sub s
        have he := (hasDerivAt_exp_smul_right M (s - u)).scomp u hlin
        let L : Mat 28 →L[ℝ] (EuclideanSpace ℝ (Fin 28) →L[ℝ] EuclideanSpace ℝ (Fin 28)) :=
          (Matrix.toEuclideanCLM (n := Fin 28) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
        have hd := L.hasFDerivAt.comp_hasDerivAt u he
        refine hd.congr_deriv ?_
        change toCLM ((-1 : ℝ) • (exp ((s - u) • M) * M)) = -toCLM (exp ((s - u) • M) * M)
        rw [neg_one_smul, toCLM_neg]
      have hd := hm.clm_apply (hz_d u)
      refine hd.congr_deriv ?_
      change (-toCLM (exp ((s - u) • M) * M)) (z u) +
          toCLM (exp ((s - u) • M)) (toCLM M (z u) - ε • y u) =
        -(ε • toCLM (exp ((s - u) • M)) (y u))
      rw [neg_apply, toCLM_mul, mul_apply_eq_comp, map_sub, map_smul]
      abel
    have hci : Continuous (fun u : ℝ => -(ε • toCLM (exp ((s - u) • M)) (y u))) := by
      have hc1 : Continuous (fun u : ℝ => toCLM (exp ((s - u) • M))) :=
        toCLM_continuous.comp ((continuous_mat_exp_smul M).comp (continuous_const.sub continuous_id))
      exact ((hc1.clm_apply hy_cont).const_smul ε).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂ (hci.intervalIntegrable 0 s)
    simp only [F₂, sub_self, zero_smul, NormedSpace.exp_zero, toCLM_one,
      ContinuousLinearMap.one_apply, sub_zero] at hftc
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_smul] at hftc
    have hadd : z s = toCLM (exp (s • M)) (z 0) - ε • ∫ u in (0 : ℝ)..s, toCLM (exp ((s - u) • M)) (y u) := by
      have h1 : toCLM (exp (s • M)) (z 0) - z s = ε • ∫ u in (0 : ℝ)..s, toCLM (exp ((s - u) • M)) (y u) := by
        have := congrArg Neg.neg hftc.symm; simpa using this
      rw [← h1]; abel
    exact hadd

/-- Triangle convolution bound via Fubini on `Ioc 0 s × Ioc 0 s`. -/
private lemma integral_triangle_conv_le {s : ℝ} (hs : 0 ≤ s)
    {k f : ℝ → ℝ} (hk_cont : Continuous k) (hf_cont : Continuous f)
    (hk_nn : ∀ t, 0 ≤ t → 0 ≤ k t) (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t)
    {K : ℝ} (hK : ∫ t in (0 : ℝ)..s, k t ≤ K) :
    IntervalIntegrable (fun u => ∫ t in (0 : ℝ)..u, k (u - t) * f t) volume 0 s ∧
    ∫ u in (0 : ℝ)..s, (∫ t in (0 : ℝ)..u, k (u - t) * f t) ≤
      K * ∫ t in (0 : ℝ)..s, f t := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) s)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let g : ℝ × ℝ → ℝ := fun p => k (p.1 - p.2) * f p.2
  have hg_cont : Continuous g := (hk_cont.comp (continuous_fst.sub continuous_snd)).mul (hf_cont.comp continuous_snd)
  let S_tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS_meas : MeasurableSet S_tri := (isClosed_le continuous_snd continuous_fst).measurableSet
  let F : ℝ × ℝ → ℝ := Set.indicator S_tri g
  have hF_int : Integrable F (μ.prod μ) := by
    have hK_box : IsCompact (Set.Icc (0 : ℝ) s ×ˢ Set.Icc (0 : ℝ) s) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨p₀, _, hp₀_max⟩ := hK_box.exists_isMaxOn
      ⟨(0, 0), ⟨le_rfl, hs⟩, ⟨le_rfl, hs⟩⟩ (hg_cont.norm.continuousOn)
    refine Integrable.mono' (integrable_const ‖g p₀‖)
      (hg_cont.measurable.indicator hS_meas).aestronglyMeasurable ?_
    have hmem : ∀ᵐ p ∂(μ.prod μ), p ∈ Set.Ioc (0 : ℝ) s ×ˢ Set.Ioc (0 : ℝ) s := by
      change ∀ᵐ p ∂((volume.restrict (Set.Ioc 0 s)).prod (volume.restrict (Set.Ioc 0 s))), _
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hmem] with p hp
    by_cases hle : p ∈ S_tri
    · simp only [F, Set.indicator_of_mem hle]
      exact hp₀_max ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩
    · simp only [F, Set.indicator_of_notMem hle, norm_zero]
      exact norm_nonneg _
  have hconv_eq : ∀ u ∈ Set.Ioc (0 : ℝ) s,
      ∫ t in (0 : ℝ)..u, k (u - t) * f t = ∫ t, F (u, t) ∂μ := fun u hu => by
    rw [intervalIntegral.integral_of_le hu.1.le]
    have heq : (fun t : ℝ => F (u, t)) = Set.indicator (Set.Iic u) (fun t => k (u - t) * f t) :=
      funext fun t => by simp [F, S_tri, g, Set.indicator]
    rw [heq, setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, min_eq_right hu.2]
  have hint_conv : IntervalIntegrable (fun u => ∫ t in (0 : ℝ)..u, k (u - t) * f t) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
    exact hF_int.integral_prod_left.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (hconv_eq u hu).symm)
  refine ⟨hint_conv, ?_⟩
  have hL : ∫ u in (0 : ℝ)..s, (∫ t in (0 : ℝ)..u, k (u - t) * f t) = ∫ u, ∫ t, F (u, t) ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hs]
    exact setIntegral_congr_fun measurableSet_Ioc hconv_eq
  rw [hL, MeasureTheory.integral_integral_swap (f := fun u t => F (u, t)) hF_int]
  have hR : K * ∫ t in (0 : ℝ)..s, f t = ∫ t, K * f t ∂μ := by
    rw [intervalIntegral.integral_of_le hs, ← MeasureTheory.integral_const_mul]
  rw [hR]
  refine integral_mono_ae ?_ ((hf_cont.const_mul K).integrableOn_Ioc) ?_
  · exact hF_int.swap.integral_prod_left
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hinner : ∫ u, F (u, t) ∂μ = (∫ u in t..s, k (u - t)) * f t := by
      have heq : (fun u : ℝ => F (u, t)) = Set.indicator (Set.Ici t) (fun u => k (u - t) * f t) :=
        funext fun u => by simp [F, S_tri, g, Set.indicator]
      rw [heq, setIntegral_indicator measurableSet_Ici,
          show Set.Ioc (0 : ℝ) s ∩ Set.Ici t = Set.Icc t s by
            ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
            exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by linarith [ht.1, h.1], h.2⟩, h.1⟩⟩,
          MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_mul_const]
    rw [hinner]
    refine mul_le_mul_of_nonneg_right ?_ (hf_nn _ ht.1.le)
    have hsub : ∫ u in t..s, k (u - t) = ∫ v in (0 : ℝ)..(s - t), k v := by
      simpa using intervalIntegral.integral_comp_sub_right k t (a := t) (b := s)
    rw [hsub]
    have hmono : ∫ v in (0 : ℝ)..(s - t), k v ≤ ∫ v in (0 : ℝ)..s, k v :=
      intervalIntegral.integral_mono_interval le_rfl (sub_nonneg.mpr ht.2) (by linarith [ht.1])
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv; exact hk_nn v (by linarith [hv.1, sub_nonneg.mpr ht.2]))
        (hk_cont.intervalIntegrable 0 s)
    exact hmono.trans hK

private lemma norm_sq_toCLM {n : ℕ} (A : Mat n) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, (∑ j : Fin n, A i j * x.ofLp j) ^ 2 = ‖toCLM A x‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, toCLM,
    Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Full flow bound and exact eq. (3.10) with `C_T = 81 * √2` for `0 < ε ≤ 1/256`. -/
theorem flow_and_lift_estimate {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 256) :
    (∀ s : ℝ, 0 ≤ s → ‖Ψ_yz ε s‖ ≤ 15 * Real.exp (-ε * s / 2)) ∧
    (∀ s : ℝ, 0 ≤ s →
      ‖T_osc ε s - ((1 + s) * Real.exp (-s)) • exp (s • B_aux ε)‖ ≤
        81 * Real.sqrt 2 * ε ^ 2 * Real.exp (-ε * s / 2) * min (s ^ 2) 1) := by
  have hε_le1 : ε ≤ 1 := by linarith
  have hC : ‖C_osc‖ ≤ 9 / 8 := norm_C_osc_le
  -- Weighted sup estimates for any initial `x₀`
  have hsup_bd : ∀ (x₀ : EuclideanSpace ℝ (Fin 56)) (T : ℝ), 0 ≤ T →
      let y : ℝ → EuclideanSpace ℝ (Fin 28) := fun u => splitTop (toCLM (Ψ_yz ε u) x₀)
      let z : ℝ → EuclideanSpace ℝ (Fin 28) := fun u => splitBot (toCLM (Ψ_yz ε u) x₀)
      ∀ s ∈ Set.Icc (0 : ℝ) T,
        Real.exp (ε * s / 2) * ‖z s‖ ≤ 4 * ‖z 0‖ + 12 * ε * ‖y 0‖ ∧
        Real.exp (ε * s / 2) * ‖y s‖ ≤ 2 * ‖y 0‖ + 9 * ‖z 0‖ := by
    intro x₀ T hT y z
    have hy_cont : Continuous (fun u : ℝ => Real.exp (ε * u / 2) * ‖y u‖) := by
      have h1 : Continuous y := splitTopCLM.continuous.comp
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 56)) x₀).continuous.comp
          (toCLM_continuous.comp (continuous_mat_exp_smul (A_yz ε))))
      exact (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)).mul h1.norm
    have hz_cont : Continuous (fun u : ℝ => Real.exp (ε * u / 2) * ‖z u‖) := by
      have h1 : Continuous z := splitBotCLM.continuous.comp
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 56)) x₀).continuous.comp
          (toCLM_continuous.comp (continuous_mat_exp_smul (A_yz ε))))
      exact (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)).mul h1.norm
    have hI_ne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT⟩
    obtain ⟨sY, hsY_mem, hsY_max⟩ := isCompact_Icc.exists_isMaxOn hI_ne hy_cont.continuousOn
    obtain ⟨sZ, hsZ_mem, hsZ_max⟩ := isCompact_Icc.exists_isMaxOn hI_ne hz_cont.continuousOn
    let Ym := Real.exp (ε * sY / 2) * ‖y sY‖
    let Zm := Real.exp (ε * sZ / 2) * ‖z sZ‖
    have hYm_le : Ym ≤ ‖y 0‖ + (9 / 4) * Zm := by
      have hy_eq := (yz_voc ε x₀ sY).1
      have h1 : ‖y sY‖ ≤ Real.exp (-ε * sY) * ‖y 0‖ +
          ε * ∫ u in (0 : ℝ)..sY, Real.exp (-ε * (sY - u)) * ((9 / 8) * ‖z u‖) := by
        calc ‖y sY‖
            ≤ ‖Real.exp (-ε * sY) • y 0‖ +
              ‖ε • ∫ u in (0 : ℝ)..sY, Real.exp (-ε * (sY - u)) • toCLM C_osc (z u)‖ := by
                exact (congrArg norm hy_eq).le.trans (norm_add_le _ _)
          _ ≤ Real.exp (-ε * sY) * ‖y 0‖ +
              ε * ∫ u in (0 : ℝ)..sY, ‖Real.exp (-ε * (sY - u)) • toCLM C_osc (z u)‖ := by
                rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
                    norm_smul, Real.norm_of_nonneg hε0.le]
                exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
                  (intervalIntegral.norm_integral_le_integral_norm hsY_mem.1) hε0.le)
          _ ≤ Real.exp (-ε * sY) * ‖y 0‖ +
              ε * ∫ u in (0 : ℝ)..sY, Real.exp (-ε * (sY - u)) * ((9 / 8) * ‖z u‖) := by
                refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hε0.le)
                refine intervalIntegral.integral_mono_on hsY_mem.1 ?_ ?_ fun u _ => ?_
                · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).smul
                    ((toCLM C_osc).continuous.comp (splitBotCLM.continuous.comp
                      ((ContinuousLinearMap.apply ℝ _ x₀).continuous.comp
                        (toCLM_continuous.comp (continuous_mat_exp_smul (A_yz ε))))))).norm.intervalIntegrable _ _
                · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
                    (continuous_const.mul (splitBotCLM.continuous.comp
                      ((ContinuousLinearMap.apply ℝ _ x₀).continuous.comp
                        (toCLM_continuous.comp (continuous_mat_exp_smul (A_yz ε))))).norm)).intervalIntegrable _ _
                · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
                  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                  exact ((toCLM C_osc).le_opNorm (z u)).trans
                    (by rw [norm_toCLM]; exact mul_le_mul_of_nonneg_right hC (norm_nonneg _))
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (ε * sY / 2)).le
      rw [mul_add, ← mul_assoc, ← Real.exp_add,
          show ε * sY / 2 + -ε * sY = -ε * sY / 2 by ring] at h2
      have hhead : Real.exp (-ε * sY / 2) * ‖y 0‖ ≤ ‖y 0‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hsY_mem.1]))
      have htail : Real.exp (ε * sY / 2) *
          (ε * ∫ u in (0 : ℝ)..sY, Real.exp (-ε * (sY - u)) * ((9 / 8) * ‖z u‖)) ≤ (9 / 4) * Zm := by
        rw [show Real.exp (ε * sY / 2) * (ε * ∫ u in (0 : ℝ)..sY, _) =
            ε * ((9 / 8) * ∫ u in (0 : ℝ)..sY, Real.exp (-ε * (sY - u) / 2) *
              (Real.exp (ε * u / 2) * ‖z u‖)) by
              rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
                  ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun u _ => ?_
              have : Real.exp (ε * sY / 2) * Real.exp (-ε * (sY - u)) =
                  Real.exp (-ε * (sY - u) / 2) * Real.exp (ε * u / 2) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              calc Real.exp (ε * sY / 2) * (ε * (Real.exp (-ε * (sY - u)) * ((9 / 8) * ‖z u‖)))
                  = ε * ((9 / 8) * ((Real.exp (ε * sY / 2) * Real.exp (-ε * (sY - u))) * ‖z u‖)) := by ring
                _ = ε * ((9 / 8) * (Real.exp (-ε * (sY - u) / 2) * (Real.exp (ε * u / 2) * ‖z u‖))) := by
                    rw [this]; ring]
        have hint : ∫ u in (0 : ℝ)..sY, Real.exp (-ε * (sY - u) / 2) * (Real.exp (ε * u / 2) * ‖z u‖) ≤
            (∫ u in (0 : ℝ)..sY, Real.exp (-ε * (sY - u) / 2)) * Zm := by
          rw [← intervalIntegral.integral_mul_const]
          refine intervalIntegral.integral_mono_on hsY_mem.1 ?_ ?_ fun u hu => ?_
          · exact ((Real.continuous_exp.comp ((continuous_const.mul (continuous_const.sub continuous_id)).div_const 2)).mul
              hz_cont).intervalIntegrable _ _
          · exact ((Real.continuous_exp.comp ((continuous_const.mul (continuous_const.sub continuous_id)).div_const 2)).mul
              continuous_const).intervalIntegrable _ _
          · exact mul_le_mul_of_nonneg_left (hsZ_max ⟨hu.1, hu.2.trans hsY_mem.2⟩) (Real.exp_pos _).le
        have hZm_nn : 0 ≤ Zm := by positivity
        have hk := exp_kernel_integral_le hε0 hsY_mem.1
        calc ε * ((9 / 8) * ∫ u in (0 : ℝ)..sY, _)
            ≤ ε * ((9 / 8) * ((2 / ε) * Zm)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (hint.trans (mul_le_mul_of_nonneg_right hk hZm_nn)) (by norm_num)) hε0.le
          _ = (9 / 4) * Zm := by field_simp [hε0.ne']; ring
      linarith
    have hZm_le : Zm ≤ 2 * ‖z 0‖ + 6 * ε * Ym := by
      have hz_eq := (yz_voc ε x₀ sZ).2
      have h1 : ‖z sZ‖ ≤ ‖exp (sZ • (D_osc + ε • C_osc))‖ * ‖z 0‖ +
          ε * ∫ u in (0 : ℝ)..sZ, ‖exp ((sZ - u) • (D_osc + ε • C_osc))‖ * ‖y u‖ := by
        calc ‖z sZ‖
            ≤ ‖toCLM (exp (sZ • (D_osc + ε • C_osc))) (z 0)‖ +
              ‖ε • ∫ u in (0 : ℝ)..sZ, toCLM (exp ((sZ - u) • (D_osc + ε • C_osc))) (y u)‖ := by
                exact (congrArg norm hz_eq).le.trans (norm_sub_le _ _)
          _ ≤ ‖exp (sZ • (D_osc + ε • C_osc))‖ * ‖z 0‖ +
              ε * ∫ u in (0 : ℝ)..sZ, ‖toCLM (exp ((sZ - u) • (D_osc + ε • C_osc))) (y u)‖ := by
                rw [norm_smul, Real.norm_of_nonneg hε0.le]
                refine add_le_add (by simpa [norm_toCLM] using (toCLM _).le_opNorm (z 0))
                  (mul_le_mul_of_nonneg_left
                    (intervalIntegral.norm_integral_le_integral_norm hsZ_mem.1) hε0.le)
          _ ≤ ‖exp (sZ • (D_osc + ε • C_osc))‖ * ‖z 0‖ +
              ε * ∫ u in (0 : ℝ)..sZ, ‖exp ((sZ - u) • (D_osc + ε • C_osc))‖ * ‖y u‖ := by
                refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hε0.le)
                have hcy : Continuous y := splitTopCLM.continuous.comp
                  ((ContinuousLinearMap.apply ℝ _ x₀).continuous.comp
                    (toCLM_continuous.comp (continuous_mat_exp_smul (A_yz ε))))
                have hce : Continuous (fun u : ℝ => toCLM (exp ((sZ - u) • (D_osc + ε • C_osc)))) :=
                  toCLM_continuous.comp ((continuous_mat_exp_smul _).comp (continuous_const.sub continuous_id))
                exact intervalIntegral.integral_mono_on hsZ_mem.1
                  ((hce.clm_apply hcy).norm.intervalIntegrable 0 sZ)
                  ((hce.norm.mul hcy.norm).intervalIntegrable 0 sZ)
                  fun u _ => by simpa [norm_toCLM] using (toCLM _).le_opNorm (y u)
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (ε * sZ / 2)).le
      rw [mul_add, ← mul_assoc] at h2
      have hhead : Real.exp (ε * sZ / 2) * ‖exp (sZ • (D_osc + ε • C_osc))‖ * ‖z 0‖ ≤ 2 * ‖z 0‖ :=
        mul_le_mul_of_nonneg_right
          ((norm_exp_D_plus_eps_C_weighted hε0.le hε_le1 hsZ_mem.1).trans (kernel_sup_le hsZ_mem.1))
          (norm_nonneg _)
      have htail : Real.exp (ε * sZ / 2) *
          (ε * ∫ u in (0 : ℝ)..sZ, ‖exp ((sZ - u) • (D_osc + ε • C_osc))‖ * ‖y u‖) ≤ 6 * ε * Ym := by
        have hce : Continuous (fun u : ℝ => ‖exp ((sZ - u) • (D_osc + ε • C_osc))‖) :=
          ((continuous_mat_exp_smul _).comp (continuous_const.sub continuous_id)).norm
        have hcy : Continuous y := splitTopCLM.continuous.comp
          ((ContinuousLinearMap.apply ℝ _ x₀).continuous.comp
            (toCLM_continuous.comp (continuous_mat_exp_smul (A_yz ε))))
        rw [show Real.exp (ε * sZ / 2) * (ε * ∫ u in (0 : ℝ)..sZ, _) =
            ε * ∫ u in (0 : ℝ)..sZ,
              (Real.exp (ε * (sZ - u) / 2) * ‖exp ((sZ - u) • (D_osc + ε • C_osc))‖) *
              (Real.exp (ε * u / 2) * ‖y u‖) by
              rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
                  ← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun u _ => ?_
              have : Real.exp (ε * sZ / 2) = Real.exp (ε * (sZ - u) / 2) * Real.exp (ε * u / 2) := by
                rw [← Real.exp_add]; congr 1; ring
              calc Real.exp (ε * sZ / 2) * (ε * (‖exp ((sZ - u) • (D_osc + ε • C_osc))‖ * ‖y u‖))
                  = ε * (Real.exp (ε * sZ / 2) * ‖exp ((sZ - u) • (D_osc + ε • C_osc))‖ * ‖y u‖) := by ring
                _ = ε * ((Real.exp (ε * (sZ - u) / 2) * ‖exp ((sZ - u) • (D_osc + ε • C_osc))‖) *
                      (Real.exp (ε * u / 2) * ‖y u‖)) := by rw [this]; ring]
        have hint : ∫ u in (0 : ℝ)..sZ,
              (Real.exp (ε * (sZ - u) / 2) * ‖exp ((sZ - u) • (D_osc + ε • C_osc))‖) *
              (Real.exp (ε * u / 2) * ‖y u‖) ≤
            (∫ u in (0 : ℝ)..sZ, (1 + (sZ - u)) * Real.exp (-(sZ - u) / 2)) * Ym := by
          rw [← intervalIntegral.integral_mul_const]
          refine intervalIntegral.integral_mono_on hsZ_mem.1 ?_ ?_ fun u hu => ?_
          · exact (((Real.continuous_exp.comp ((continuous_const.mul (continuous_const.sub continuous_id)).div_const 2)).mul
              hce).mul hy_cont).intervalIntegrable _ _
          · exact (((continuous_const.add (continuous_const.sub continuous_id)).mul
              (Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.div_const 2))).mul
              continuous_const).intervalIntegrable _ _
          · exact mul_le_mul (norm_exp_D_plus_eps_C_weighted hε0.le hε_le1 (sub_nonneg.mpr hu.2))
              (hsY_max ⟨hu.1, hu.2.trans hsZ_mem.2⟩) (by positivity) (by
                have : 0 ≤ sZ - u := sub_nonneg.mpr hu.2; positivity)
        have hYm_nn : 0 ≤ Ym := by positivity
        have hk := kernel_integral_le hsZ_mem.1
        calc ε * ∫ u in (0 : ℝ)..sZ, _
            ≤ ε * (6 * Ym) := mul_le_mul_of_nonneg_left
              (hint.trans (mul_le_mul_of_nonneg_right hk hYm_nn)) hε0.le
          _ = 6 * ε * Ym := by ring
      linarith
    have hZ_final : Zm ≤ 4 * ‖z 0‖ + 12 * ε * ‖y 0‖ := by
      have : 27 / 2 * ε ≤ 1 / 2 := by linarith
      nlinarith [norm_nonneg (y 0), norm_nonneg (z 0), show 0 ≤ Zm by positivity]
    have hY_final : Ym ≤ 2 * ‖y 0‖ + 9 * ‖z 0‖ := by
      nlinarith [norm_nonneg (y 0), norm_nonneg (z 0)]
    intro s hs
    exact ⟨(hsZ_max hs).trans hZ_final, (hsY_max hs).trans hY_final⟩
  constructor
  · -- Full flow norm bound `‖Ψ_yz ε s‖ ≤ 15 * exp (-ε s / 2)`
    intro s hs
    refine rect_opNorm_le_of_sq (Ψ_yz ε s) (by positivity) fun x₀ => ?_
    have ⟨hZ, hY⟩ := hsup_bd x₀ s hs s ⟨hs, le_rfl⟩
    let y₀ := splitTop x₀
    let z₀ := splitBot x₀
    have h0 : ‖x₀‖ ^ 2 = ‖y₀‖ ^ 2 + ‖z₀‖ ^ 2 := split_vec_norm_sq (m := 28) x₀
    have hy0_le : ‖y₀‖ ≤ ‖x₀‖ := le_of_sq_le_sq (by rw [h0]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg x₀)
    have hz0_le : ‖z₀‖ ≤ ‖x₀‖ := le_of_sq_le_sq (by rw [h0]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg x₀)
    have hsplit : ∑ i : Fin 56, (∑ j : Fin 56, Ψ_yz ε s i j * x₀.ofLp j) ^ 2 =
        ‖splitTop (toCLM (Ψ_yz ε s) x₀)‖ ^ 2 + ‖splitBot (toCLM (Ψ_yz ε s) x₀)‖ ^ 2 := by
      rw [norm_sq_toCLM, split_vec_norm_sq (m := 28)]; rfl
    rw [hsplit]
    have hY' : ‖splitTop (toCLM (Ψ_yz ε s) x₀)‖ ≤ 11 * Real.exp (-ε * s / 2) * ‖x₀‖ := by
      have h1 : ‖splitTop (toCLM (Ψ_yz ε s) x₀)‖ ≤ Real.exp (-ε * s / 2) * (2 * ‖y₀‖ + 9 * ‖z₀‖) := by
        have := mul_le_mul_of_nonneg_left hY (Real.exp_pos (-ε * s / 2)).le
        rw [← mul_assoc, ← Real.exp_add, show -ε * s / 2 + ε * s / 2 = 0 by ring,
            Real.exp_zero, one_mul] at this
        have hzΨ : Ψ_yz ε 0 = 1 := by simp [Ψ_yz]
        simpa [y₀, z₀, hzΨ, toCLM_one] using this
      have h2 : 2 * ‖y₀‖ + 9 * ‖z₀‖ ≤ 11 * ‖x₀‖ := by linarith
      calc ‖splitTop (toCLM (Ψ_yz ε s) x₀)‖
          ≤ Real.exp (-ε * s / 2) * (2 * ‖y₀‖ + 9 * ‖z₀‖) := h1
        _ ≤ Real.exp (-ε * s / 2) * (11 * ‖x₀‖) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = 11 * Real.exp (-ε * s / 2) * ‖x₀‖ := by ring
    have hZ' : ‖splitBot (toCLM (Ψ_yz ε s) x₀)‖ ≤ 5 * Real.exp (-ε * s / 2) * ‖x₀‖ := by
      have h1 : ‖splitBot (toCLM (Ψ_yz ε s) x₀)‖ ≤ Real.exp (-ε * s / 2) * (4 * ‖z₀‖ + 12 * ε * ‖y₀‖) := by
        have := mul_le_mul_of_nonneg_left hZ (Real.exp_pos (-ε * s / 2)).le
        rw [← mul_assoc, ← Real.exp_add, show -ε * s / 2 + ε * s / 2 = 0 by ring,
            Real.exp_zero, one_mul] at this
        have hzΨ : Ψ_yz ε 0 = 1 := by simp [Ψ_yz]
        simpa [y₀, z₀, hzΨ, toCLM_one] using this
      have h2 : 4 * ‖z₀‖ + 12 * ε * ‖y₀‖ ≤ 5 * ‖x₀‖ := by
        have hεy : 12 * ε * ‖y₀‖ ≤ ‖y₀‖ := by nlinarith [norm_nonneg y₀, hε1]
        linarith
      calc ‖splitBot (toCLM (Ψ_yz ε s) x₀)‖
          ≤ Real.exp (-ε * s / 2) * (4 * ‖z₀‖ + 12 * ε * ‖y₀‖) := h1
        _ ≤ Real.exp (-ε * s / 2) * (5 * ‖x₀‖) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = 5 * Real.exp (-ε * s / 2) * ‖x₀‖ := by ring
    have hY2 := pow_le_pow_left₀ (norm_nonneg _) hY' 2
    have hZ2 := pow_le_pow_left₀ (norm_nonneg _) hZ' 2
    have hsum : (11 * Real.exp (-ε * s / 2) * ‖x₀‖) ^ 2 + (5 * Real.exp (-ε * s / 2) * ‖x₀‖) ^ 2 ≤
        (15 * Real.exp (-ε * s / 2) * ‖x₀‖) ^ 2 := by
      nlinarith [sq_nonneg (Real.exp (-ε * s / 2) * ‖x₀‖)]
    exact (add_le_add hY2 hZ2).trans hsum
  · -- Lift estimate eq. (3.10) with `C_T = 81 * √2`
    intro s hs
    have hfree : ∀ v : EuclideanSpace ℝ (Fin 14),
        let x₀ : EuclideanSpace ℝ (Fin 56) := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) I_diag v
        ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) P_z2)
          (toCLM (blk2 0 0 0 (exp (s • (D_osc + ε • C_osc)))) x₀) =
          toCLM (((1 + s) * Real.exp (-s)) • exp (s • B_aux ε)) v := by
      intro v x₀
      ext i
      have hxb : ∀ k : Fin 28, (splitBot x₀).ofLp k = v.ofLp ⟨k.val % 14, by omega⟩ := fun k => by
        change ∑ j : Fin 14, I_diag ⟨28 + k.val, by omega⟩ j * v.ofLp j = _
        rw [Finset.sum_eq_single ⟨k.val % 14, by omega⟩]
        · simp [I_diag, show (28 + k.val) % 14 = k.val % 14 by omega]
        · intro j _ hj; simp [I_diag, show (28 + k.val) % 14 = k.val % 14 by omega,
            show j.val ≠ k.val % 14 from fun he => hj (Fin.ext he)]
        · intro h; exact absurd (Finset.mem_univ _) h
      change ∑ k : Fin 56, P_z2 i k *
        (∑ l : Fin 56, blk2 0 0 0 (exp (s • (D_osc + ε • C_osc))) k l * x₀.ofLp l) = _
      rw [Finset.sum_eq_single ⟨42 + i.val, by omega⟩]
      · have hP1 : P_z2 i ⟨42 + i.val, by omega⟩ = 1 := by
          unfold P_z2; rw [Matrix.of_apply, if_pos ⟨by dsimp; omega, by dsimp; omega⟩]
        rw [hP1, one_mul]
        rw [sum_fin_double (m := 28)]
        have h0 : ∑ l : Fin 28, blk2 0 0 0 (exp (s • (D_osc + ε • C_osc)))
            ⟨42 + i.val, by omega⟩ ⟨l.val, by omega⟩ * x₀.ofLp ⟨l.val, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun l _ => by simp [blk2, show ¬(42 + i.val < 28) by omega, l.isLt]
        rw [h0, zero_add, exp_D_plus_eps_C, sum_fin_double (m := 14)]
        have hs1 : ∑ l : Fin 14, blk2 (0 : Mat 28) 0 0
              (blk2 (Real.exp (-s) • exp (s • B_aux ε)) 0
                ((s * Real.exp (-s)) • exp (s • B_aux ε)) (Real.exp (-s) • exp (s • B_aux ε)))
              ⟨42 + i.val, by omega⟩ ⟨28 + l.val, by omega⟩ * x₀.ofLp ⟨28 + l.val, by omega⟩ =
            (s * Real.exp (-s)) * ∑ l : Fin 14, exp (s • B_aux ε) i l * v.ofLp l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
          have h1 : x₀.ofLp ⟨28 + l.val, by omega⟩ = v.ofLp l := by
            simpa [splitBot, show l.val % 14 = l.val by omega] using hxb ⟨l.val, by omega⟩
          simp [blk2, show ¬(42 + i.val < 28) by omega, show ¬(42 + i.val - 28 < 14) by omega,
            show 42 + i.val - 28 - 14 = i.val by omega, l.isLt, h1]; ring
        have hs2 : ∑ l : Fin 14, blk2 (0 : Mat 28) 0 0
              (blk2 (Real.exp (-s) • exp (s • B_aux ε)) 0
                ((s * Real.exp (-s)) • exp (s • B_aux ε)) (Real.exp (-s) • exp (s • B_aux ε)))
              ⟨42 + i.val, by omega⟩ ⟨28 + (14 + l.val), by omega⟩ * x₀.ofLp ⟨28 + (14 + l.val), by omega⟩ =
            Real.exp (-s) * ∑ l : Fin 14, exp (s • B_aux ε) i l * v.ofLp l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
          have h1 : x₀.ofLp ⟨28 + (14 + l.val), by omega⟩ = v.ofLp l := by
            simpa [splitBot, show (14 + l.val) % 14 = l.val by omega] using hxb ⟨14 + l.val, by omega⟩
          simp [blk2, show ¬(42 + i.val < 28) by omega, show ¬(42 + i.val - 28 < 14) by omega,
            show 42 + i.val - 28 - 14 = i.val by omega,
            show ¬(14 + l.val < 14) by omega, show 14 + l.val - 14 = l.val by omega, h1]; ring
        rw [hs1, hs2, ← add_mul, show s * Real.exp (-s) + Real.exp (-s) = (1 + s) * Real.exp (-s) by ring]
        change _ = ∑ x : Fin 14, (((1 + s) * Real.exp (-s)) • exp (s • B_aux ε)) i x * v.ofLp x
        simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      · intro k _ hk
        have hP0 : P_z2 i k = 0 := by
          unfold P_z2; rw [Matrix.of_apply, if_neg fun ⟨a, b⟩ => hk (Fin.ext (by dsimp; omega))]
        rw [hP0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Apply `rect_opNorm_le_of_sq` to the error matrix
    refine rect_opNorm_le_of_sq _ (by positivity) fun v => ?_
    let x₀ : EuclideanSpace ℝ (Fin 56) := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) I_diag v
    let y : ℝ → EuclideanSpace ℝ (Fin 28) := fun u => splitTop (toCLM (Ψ_yz ε u) x₀)
    let z : ℝ → EuclideanSpace ℝ (Fin 28) := fun u => splitBot (toCLM (Ψ_yz ε u) x₀)
    have hy0 : y 0 = 0 := by
      ext i
      have hzΨ : Ψ_yz ε 0 = 1 := by simp [Ψ_yz]
      change (splitTop (toCLM (Ψ_yz ε 0) x₀)).ofLp i = 0
      rw [hzΨ, toCLM_one, ContinuousLinearMap.one_apply]
      change ∑ j : Fin 14, I_diag ⟨i.val, by omega⟩ j * v.ofLp j = 0
      exact Finset.sum_eq_zero fun j _ => by simp [I_diag, show ¬(28 ≤ i.val) by omega]
    have hz0_norm : ‖z 0‖ ≤ Real.sqrt 2 * ‖v‖ := by
      have hle := ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) I_diag).le_opNorm v
      rw [← Matrix.l2_opNorm_def] at hle
      have h1 : ‖x₀‖ ≤ Real.sqrt 2 * ‖v‖ :=
        hle.trans (mul_le_mul_of_nonneg_right norm_I_diag_le (norm_nonneg v))
      have h2 : ‖splitBot x₀‖ ≤ ‖x₀‖ :=
        le_of_sq_le_sq (by rw [split_vec_norm_sq (m := 28) x₀]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg x₀)
      have hzΨ : Ψ_yz ε 0 = 1 := by simp [Ψ_yz]
      change ‖splitBot (toCLM (Ψ_yz ε 0) x₀)‖ ≤ Real.sqrt 2 * ‖v‖
      rw [hzΨ, toCLM_one, ContinuousLinearMap.one_apply]
      exact h2.trans h1
    have hdiff_eq : toCLM (T_osc ε s - ((1 + s) * Real.exp (-s)) • exp (s • B_aux ε)) v =
        WithLp.toLp 2 (fun i : Fin 14 =>
          (z s - toCLM (exp (s • (D_osc + ε • C_osc))) (z 0)).ofLp ⟨14 + i.val, by omega⟩) := by
      rw [toCLM_sub, ContinuousLinearMap.sub_apply]
      have hterm1 : toCLM (T_osc ε s) v = WithLp.toLp 2 (fun i : Fin 14 => (z s).ofLp ⟨14 + i.val, by omega⟩) := by
        ext i
        change ∑ j : Fin 14, T_osc ε s i j * v.ofLp j = (z s).ofLp ⟨14 + i.val, by omega⟩
        simp only [T_osc, z, splitBot, toCLM, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, x₀]
        change ∑ j : Fin 14, (∑ k : Fin 56, (∑ l : Fin 56, P_z2 i l * Ψ_yz ε s l k) * I_diag k j) * v.ofLp j =
          ∑ k : Fin 56, Ψ_yz ε s ⟨28 + (14 + i.val), by omega⟩ k * ∑ j : Fin 14, I_diag k j * v.ofLp j
        have hP_row : ∀ k : Fin 56, ∑ l : Fin 56, P_z2 i l * Ψ_yz ε s l k =
            Ψ_yz ε s ⟨28 + (14 + i.val), by omega⟩ k := fun k => by
          rw [Finset.sum_eq_single ⟨42 + i.val, by omega⟩]
          · have hP1 : P_z2 i ⟨42 + i.val, by omega⟩ = 1 := by
              unfold P_z2; rw [Matrix.of_apply, if_pos ⟨by dsimp; omega, by dsimp; omega⟩]
            rw [hP1, one_mul]
            exact congrFun (congrArg (Ψ_yz ε s) (Fin.ext (by dsimp; omega))) k
          · intro l _ hl
            have hP0 : P_z2 i l = 0 := by
              unfold P_z2; rw [Matrix.of_apply, if_neg fun ⟨a, b⟩ => hl (Fin.ext (by dsimp; omega))]
            rw [hP0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hP_row, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      have hterm2 : toCLM (((1 + s) * Real.exp (-s)) • exp (s • B_aux ε)) v =
          WithLp.toLp 2 (fun i : Fin 14 => (toCLM (exp (s • (D_osc + ε • C_osc))) (z 0)).ofLp ⟨14 + i.val, by omega⟩) := by
        ext i
        have hfree' := congrArg (fun u : EuclideanSpace ℝ (Fin 14) => u.ofLp i) (hfree v)
        rw [← hfree']
        have hzΨ : Ψ_yz ε 0 = 1 := by simp [Ψ_yz]
        dsimp only [z]
        rw [hzΨ, toCLM_one, ContinuousLinearMap.one_apply]
        change ∑ k : Fin 56, P_z2 i k *
            (∑ l : Fin 56, blk2 0 0 0 (exp (s • (D_osc + ε • C_osc))) k l * x₀.ofLp l) =
          ∑ l : Fin 28, exp (s • (D_osc + ε • C_osc)) ⟨14 + i.val, by omega⟩ l * x₀.ofLp ⟨28 + l.val, by omega⟩
        rw [Finset.sum_eq_single ⟨42 + i.val, by omega⟩]
        · have hP1 : P_z2 i ⟨42 + i.val, by omega⟩ = 1 := by
            unfold P_z2; rw [Matrix.of_apply, if_pos ⟨by dsimp; omega, by dsimp; omega⟩]
          rw [hP1, one_mul]
          rw [sum_fin_double (m := 28)]
          have h0 : ∑ l : Fin 28, blk2 0 0 0 (exp (s • (D_osc + ε • C_osc)))
              ⟨42 + i.val, by omega⟩ ⟨l.val, by omega⟩ * x₀.ofLp ⟨l.val, by omega⟩ = 0 :=
            Finset.sum_eq_zero fun l _ => by simp [blk2, show ¬(42 + i.val < 28) by omega, l.isLt]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp [blk2, show ¬(42 + i.val < 28) by omega, show ¬(28 + l.val < 28) by omega,
            show 42 + i.val - 28 = 14 + i.val by omega, show 28 + l.val - 28 = l.val by omega]
        · intro k _ hk
          have hP0 : P_z2 i k = 0 := by
            unfold P_z2; rw [Matrix.of_apply, if_neg fun ⟨a, b⟩ => hk (Fin.ext (by dsimp; omega))]
          rw [hP0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hterm1, hterm2]; ext i; rfl
    have hnorm_le_zerr : ‖toCLM (T_osc ε s - ((1 + s) * Real.exp (-s)) • exp (s • B_aux ε)) v‖ ≤
        ‖z s - toCLM (exp (s • (D_osc + ε • C_osc))) (z 0)‖ := by
      rw [hdiff_eq]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [sum_fin_double (m := 14)]
      have hnn : 0 ≤ ∑ k : Fin 14, (z s - toCLM (exp (s • (D_osc + ε • C_osc))) (z 0)).ofLp ⟨k.val, by omega⟩ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hz_err_eq : z s - toCLM (exp (s • (D_osc + ε • C_osc))) (z 0) =
        -(ε • ∫ u in (0 : ℝ)..s, toCLM (exp ((s - u) • (D_osc + ε • C_osc))) (y u)) := by
      have h2 : z s = toCLM (exp (s • (D_osc + ε • C_osc))) (z 0) -
          ε • ∫ u in (0 : ℝ)..s, toCLM (exp ((s - u) • (D_osc + ε • C_osc))) (y u) := (yz_voc ε x₀ s).2
      rw [h2]; abel
    have hcont_y : Continuous y := splitTopCLM.continuous.comp
      ((ContinuousLinearMap.apply ℝ _ x₀).continuous.comp
        (toCLM_continuous.comp (continuous_mat_exp_smul (A_yz ε))))
    have hcont_z : Continuous z := splitBotCLM.continuous.comp
      ((ContinuousLinearMap.apply ℝ _ x₀).continuous.comp
        (toCLM_continuous.comp (continuous_mat_exp_smul (A_yz ε))))
    have hbound_vec : ‖z s - toCLM (exp (s • (D_osc + ε • C_osc))) (z 0)‖ ≤
        81 * Real.sqrt 2 * ε ^ 2 * Real.exp (-ε * s / 2) * min (s ^ 2) 1 * ‖v‖ := by
      rw [hz_err_eq, norm_neg, norm_smul, Real.norm_of_nonneg hε0.le]
      have hce : Continuous (fun u : ℝ => toCLM (exp ((s - u) • (D_osc + ε • C_osc)))) :=
        toCLM_continuous.comp ((continuous_mat_exp_smul _).comp (continuous_const.sub continuous_id))
      have hw : Real.exp (ε * s / 2) *
          (ε * ‖∫ u in (0 : ℝ)..s, toCLM (exp ((s - u) • (D_osc + ε • C_osc))) (y u)‖) ≤
          ε * ∫ u in (0 : ℝ)..s, (1 + (s - u)) * Real.exp (-(s - u) / 2) *
            (Real.exp (ε * u / 2) * ‖y u‖) := by
        have h1 : ‖∫ u in (0 : ℝ)..s, toCLM (exp ((s - u) • (D_osc + ε • C_osc))) (y u)‖ ≤
            ∫ u in (0 : ℝ)..s, ‖exp ((s - u) • (D_osc + ε • C_osc))‖ * ‖y u‖ :=
          (intervalIntegral.norm_integral_le_integral_norm hs).trans
            (intervalIntegral.integral_mono_on hs
              ((hce.clm_apply hcont_y).norm.intervalIntegrable 0 s)
              ((hce.norm.mul hcont_y.norm).intervalIntegrable 0 s)
              fun u _ => by simpa [norm_toCLM] using (toCLM _).le_opNorm (y u))
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.exp_pos (ε * s / 2)).le hε0.le)
        have hrew : Real.exp (ε * s / 2) * (ε * ∫ u in (0 : ℝ)..s,
              ‖exp ((s - u) • (D_osc + ε • C_osc))‖ * ‖y u‖) =
            ε * ∫ u in (0 : ℝ)..s,
              (Real.exp (ε * (s - u) / 2) * ‖exp ((s - u) • (D_osc + ε • C_osc))‖) *
              (Real.exp (ε * u / 2) * ‖y u‖) := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u _ => ?_
          have : Real.exp (ε * s / 2) = Real.exp (ε * (s - u) / 2) * Real.exp (ε * u / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (ε * s / 2) * (ε * (‖exp ((s - u) • (D_osc + ε • C_osc))‖ * ‖y u‖))
              = ε * (Real.exp (ε * s / 2) * ‖exp ((s - u) • (D_osc + ε • C_osc))‖ * ‖y u‖) := by ring
            _ = ε * ((Real.exp (ε * (s - u) / 2) * ‖exp ((s - u) • (D_osc + ε • C_osc))‖) *
                  (Real.exp (ε * u / 2) * ‖y u‖)) := by rw [this]; ring
        have h3 : ∫ u in (0 : ℝ)..s,
              (Real.exp (ε * (s - u) / 2) * ‖exp ((s - u) • (D_osc + ε • C_osc))‖) *
              (Real.exp (ε * u / 2) * ‖y u‖) ≤
            ∫ u in (0 : ℝ)..s, (1 + (s - u)) * Real.exp (-(s - u) / 2) *
              (Real.exp (ε * u / 2) * ‖y u‖) :=
          intervalIntegral.integral_mono_on hs
            ((((Real.continuous_exp.comp ((continuous_const.mul (continuous_const.sub continuous_id)).div_const 2)).mul
              (((continuous_mat_exp_smul (D_osc + ε • C_osc)).comp (continuous_const.sub continuous_id)).norm)).mul
              ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)).mul hcont_y.norm)).intervalIntegrable 0 s)
            ((((continuous_const.add (continuous_const.sub continuous_id)).mul
              (Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.div_const 2))).mul
              ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)).mul hcont_y.norm)).intervalIntegrable 0 s)
            fun u hu => mul_le_mul_of_nonneg_right
              (norm_exp_D_plus_eps_C_weighted hε0.le hε_le1 (sub_nonneg.mpr hu.2)) (by positivity)
        linarith [mul_le_mul_of_nonneg_left h3 hε0.le]
      -- Weighted `y` bound: `e^{εu/2} ‖y u‖ ≤ (9/8) ε ∫_0^u e^{εt/2} ‖z t‖ dt`
      have hY_int : ∀ u : ℝ, 0 ≤ u →
          Real.exp (ε * u / 2) * ‖y u‖ ≤
            (9 / 8) * ε * ∫ t in (0 : ℝ)..u, Real.exp (ε * t / 2) * ‖z t‖ := fun u hu => by
        have hy_eq : y u = Real.exp (-ε * u) • y 0 +
            ε • ∫ t in (0 : ℝ)..u, Real.exp (-ε * (u - t)) • toCLM C_osc (z t) := (yz_voc ε x₀ u).1
        rw [hy0, smul_zero, zero_add] at hy_eq
        have h1 : ‖y u‖ ≤ ε * ∫ t in (0 : ℝ)..u, Real.exp (-ε * (u - t)) * ((9 / 8) * ‖z t‖) := by
          rw [hy_eq, norm_smul, Real.norm_of_nonneg hε0.le]
          refine mul_le_mul_of_nonneg_left
            ((intervalIntegral.norm_integral_le_integral_norm hu).trans ?_) hε0.le
          exact intervalIntegral.integral_mono_on hu
            (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).smul
              ((toCLM C_osc).continuous.comp hcont_z)).norm.intervalIntegrable 0 u)
            (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
              (continuous_const.mul hcont_z.norm)).intervalIntegrable 0 u)
            fun t _ => by
              rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
              exact mul_le_mul_of_nonneg_left (((toCLM C_osc).le_opNorm (z t)).trans
                (by rw [norm_toCLM]; exact mul_le_mul_of_nonneg_right hC (norm_nonneg _))) (Real.exp_pos _).le
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (ε * u / 2)).le
        refine h2.trans ?_
        have heq_int : Real.exp (ε * u / 2) * (ε * ∫ t in (0 : ℝ)..u,
              Real.exp (-ε * (u - t)) * ((9 / 8) * ‖z t‖)) =
            (9 / 8) * ε * ∫ t in (0 : ℝ)..u,
              Real.exp (-ε * (u - t) / 2) * (Real.exp (ε * t / 2) * ‖z t‖) := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => ?_
          have : Real.exp (ε * u / 2) * Real.exp (-ε * (u - t)) =
              Real.exp (-ε * (u - t) / 2) * Real.exp (ε * t / 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp (ε * u / 2) * (ε * (Real.exp (-ε * (u - t)) * (9 / 8 * ‖z t‖)))
              = (9 / 8) * ε * ((Real.exp (ε * u / 2) * Real.exp (-ε * (u - t))) * ‖z t‖) := by ring
            _ = (9 / 8) * ε * (Real.exp (-ε * (u - t) / 2) * (Real.exp (ε * t / 2) * ‖z t‖)) := by
                rw [this]; ring
        rw [heq_int]
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hu ?_ ?_ fun t ht => ?_) (by positivity)
        · exact ((Real.continuous_exp.comp ((continuous_const.mul (continuous_const.sub continuous_id)).div_const 2)).mul
            ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)).mul hcont_z.norm)).intervalIntegrable _ _
        · exact ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)).mul hcont_z.norm).intervalIntegrable _ _
        · exact mul_le_of_le_one_left (by positivity)
            (Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht.2]))
      have hw_final : Real.exp (ε * s / 2) *
          (ε * ‖∫ u in (0 : ℝ)..s, toCLM (exp ((s - u) • (D_osc + ε • C_osc))) (y u)‖) ≤
          81 * Real.sqrt 2 * ε ^ 2 * min (s ^ 2) 1 * ‖v‖ := by
        rcases le_or_gt s 1 with hs1 | hs1
        · -- Case `0 ≤ s ≤ 1`: `min (s^2) 1 = s^2`, use `Z(t) ≤ 4 ‖z 0‖`
          rw [min_eq_left (by nlinarith : s ^ 2 ≤ 1)]
          have hY_lin : ∀ u ∈ Set.Icc (0 : ℝ) s,
              Real.exp (ε * u / 2) * ‖y u‖ ≤ (9 / 2) * ε * u * ‖z 0‖ := fun u hu => by
            have h1 := hY_int u hu.1
            have h2 : ∫ t in (0 : ℝ)..u, Real.exp (ε * t / 2) * ‖z t‖ ≤ 4 * ‖z 0‖ * u := by
              have hc : ∫ t in (0 : ℝ)..u, (4 * ‖z 0‖ : ℝ) = 4 * ‖z 0‖ * u := by
                rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
              rw [← hc]
              refine intervalIntegral.integral_mono_on hu.1
                (((Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)).mul hcont_z.norm).intervalIntegrable 0 u)
                intervalIntegrable_const fun t ht => ?_
              have hZ : Real.exp (ε * t / 2) * ‖z t‖ ≤ 4 * ‖z 0‖ + 12 * ε * ‖y 0‖ :=
                (hsup_bd x₀ s hs t ⟨ht.1, ht.2.trans hu.2⟩).1
              rw [hy0, norm_zero, mul_zero, add_zero] at hZ
              exact hZ
            calc _ ≤ (9 / 8) * ε * (4 * ‖z 0‖ * u) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
              _ = (9 / 2) * ε * u * ‖z 0‖ := by ring
          have hint_lin : ∫ u in (0 : ℝ)..s, (1 + (s - u)) * Real.exp (-(s - u) / 2) *
                (Real.exp (ε * u / 2) * ‖y u‖) ≤ (9 / 2) * ε * ‖z 0‖ * s ^ 2 := by
            have h2 : ∫ u in (0 : ℝ)..s, (1 + (s - u)) * Real.exp (-(s - u) / 2) *
                  (Real.exp (ε * u / 2) * ‖y u‖) ≤
                ∫ u in (0 : ℝ)..s, 2 * ((9 / 2) * ε * u * ‖z 0‖) :=
              intervalIntegral.integral_mono_on hs
                ((((continuous_const.add (continuous_const.sub continuous_id)).mul
                  (Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.div_const 2))).mul
                  ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)).mul hcont_y.norm)).intervalIntegrable 0 s)
                ((by fun_prop : Continuous fun u => 2 * ((9 / 2) * ε * u * ‖z 0‖)).intervalIntegrable 0 s)
                fun u hu => mul_le_mul (kernel_sup_le (sub_nonneg.mpr hu.2)) (hY_lin u hu) (by positivity) (by norm_num)
            have heval : ∫ u in (0 : ℝ)..s, 2 * ((9 / 2) * ε * u * ‖z 0‖) = (9 / 2) * ε * ‖z 0‖ * s ^ 2 := by
              have hfun : (fun u : ℝ => 2 * ((9 / 2) * ε * u * ‖z 0‖)) = fun u => (9 * ε * ‖z 0‖) * u :=
                funext fun u => by ring
              have hint_id : ∫ u in (0 : ℝ)..s, u = s ^ 2 / 2 := by
                have := intervalIntegral.integral_eq_sub_of_hasDerivAt
                  (fun u _ => by simpa [mul_div_cancel_left₀] using (hasDerivAt_pow 2 u).div_const 2)
                  (continuous_id.intervalIntegrable 0 s)
                simpa using this
              rw [hfun, intervalIntegral.integral_const_mul, hint_id]; ring
            linarith
          have hfin : ε * ((9 / 2) * ε * ‖z 0‖ * s ^ 2) ≤ 81 * Real.sqrt 2 * ε ^ 2 * s ^ 2 * ‖v‖ := by
            have h1 : (9 / 2 : ℝ) * ‖z 0‖ ≤ 81 * Real.sqrt 2 * ‖v‖ := by
              nlinarith [hz0_norm, norm_nonneg v, Real.sqrt_nonneg 2]
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ε ^ 2 * s ^ 2)
            linarith
          exact hw.trans ((mul_le_mul_of_nonneg_left hint_lin hε0.le).trans hfin)
        · -- Case `s > 1`: `min (s^2) 1 = 1`, use Fubini to prove `I_Z s ≤ 12 ‖z 0‖`
          rw [min_eq_right (by nlinarith : 1 ≤ s ^ 2), mul_one]
          let Zf : ℝ → ℝ := fun u => Real.exp (ε * u / 2) * ‖z u‖
          let Yf : ℝ → ℝ := fun u => Real.exp (ε * u / 2) * ‖y u‖
          have hZf_cont : Continuous Zf :=
            (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)).mul hcont_z.norm
          have hYf_cont : Continuous Yf :=
            (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)).mul hcont_y.norm
          let IZ : ℝ := ∫ u in (0 : ℝ)..s, Zf u
          let IY : ℝ := ∫ u in (0 : ℝ)..s, Yf u
          have hIY_le : IY ≤ (9 / 4) * IZ := by
            have hk_eps : ∫ v in (0 : ℝ)..s, Real.exp (-ε * v / 2) ≤ 2 / ε := by
              have h := exp_kernel_integral_le hε0 hs
              have heq : ∫ v in (0 : ℝ)..s, Real.exp (-ε * v / 2) =
                  ∫ u in (0 : ℝ)..s, Real.exp (-ε * (s - u) / 2) := by
                have hc := intervalIntegral.integral_comp_sub_left
                  (fun v : ℝ => Real.exp (-ε * v / 2)) s (a := 0) (b := s)
                simp only [sub_self, sub_zero] at hc
                exact hc.symm
              linarith
            have ⟨hint1, hswap⟩ := integral_triangle_conv_le hs
              (by fun_prop : Continuous fun v => Real.exp (-ε * v / 2)) hZf_cont
              (fun _ _ => (Real.exp_pos _).le) (fun _ _ => by positivity) hk_eps
            have h1 : IY ≤ (9 / 8) * ε * ∫ u in (0 : ℝ)..s,
                ∫ t in (0 : ℝ)..u, Real.exp (-ε * (u - t) / 2) * Zf t := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_mono_on hs (hYf_cont.intervalIntegrable 0 s)
                (hint1.const_mul _) fun u hu => ?_
              have hy_eq : y u = Real.exp (-ε * u) • y 0 +
                  ε • ∫ t in (0 : ℝ)..u, Real.exp (-ε * (u - t)) • toCLM C_osc (z t) := (yz_voc ε x₀ u).1
              rw [hy0, smul_zero, zero_add] at hy_eq
              have hpt : ‖y u‖ ≤ ε * ∫ t in (0 : ℝ)..u, Real.exp (-ε * (u - t)) * ((9 / 8) * ‖z t‖) := by
                rw [hy_eq, norm_smul, Real.norm_of_nonneg hε0.le]
                refine mul_le_mul_of_nonneg_left
                  ((intervalIntegral.norm_integral_le_integral_norm hu.1).trans ?_) hε0.le
                exact intervalIntegral.integral_mono_on hu.1
                  (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).smul
                    ((toCLM C_osc).continuous.comp hcont_z)).norm.intervalIntegrable 0 u)
                  (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
                    (continuous_const.mul hcont_z.norm)).intervalIntegrable 0 u)
                  fun t _ => by
                    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
                    exact mul_le_mul_of_nonneg_left (((toCLM C_osc).le_opNorm (z t)).trans
                      (by rw [norm_toCLM]; exact mul_le_mul_of_nonneg_right hC (norm_nonneg _))) (Real.exp_pos _).le
              have hmul := mul_le_mul_of_nonneg_left hpt (Real.exp_pos (ε * u / 2)).le
              refine hmul.trans_eq ?_
              have heq_int : Real.exp (ε * u / 2) * (ε * ∫ t in (0 : ℝ)..u,
                    Real.exp (-ε * (u - t)) * ((9 / 8) * ‖z t‖)) =
                  (9 / 8) * ε * ∫ t in (0 : ℝ)..u,
                    Real.exp (-ε * (u - t) / 2) * Zf t := by
                rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
                    ← intervalIntegral.integral_const_mul]
                refine intervalIntegral.integral_congr fun t _ => ?_
                have : Real.exp (ε * u / 2) * Real.exp (-ε * (u - t)) =
                    Real.exp (-ε * (u - t) / 2) * Real.exp (ε * t / 2) := by
                  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                simp only [Zf]
                calc Real.exp (ε * u / 2) * (ε * (Real.exp (-ε * (u - t)) * (9 / 8 * ‖z t‖)))
                    = (9 / 8) * ε * ((Real.exp (ε * u / 2) * Real.exp (-ε * (u - t))) * ‖z t‖) := by ring
                  _ = (9 / 8) * ε * (Real.exp (-ε * (u - t) / 2) * (Real.exp (ε * t / 2) * ‖z t‖)) := by
                      rw [this]; ring
              exact heq_int
            calc IY ≤ (9 / 8) * ε * ((2 / ε) * IZ) :=
                  h1.trans (mul_le_mul_of_nonneg_left hswap (by positivity))
              _ = (9 / 4) * IZ := by field_simp [hε0.ne']; ring
          have hIZ_le : IZ ≤ 12 * ‖z 0‖ := by
            have hk_le6 : ∫ u in (0 : ℝ)..s, (1 + u) * Real.exp (-u / 2) ≤ 6 := by
              have h := kernel_integral_le hs
              have heq : ∫ v in (0 : ℝ)..s, (1 + v) * Real.exp (-v / 2) =
                  ∫ u in (0 : ℝ)..s, (1 + (s - u)) * Real.exp (-(s - u) / 2) := by
                have hc := intervalIntegral.integral_comp_sub_left
                  (fun v : ℝ => (1 + v) * Real.exp (-v / 2)) s (a := 0) (b := s)
                simp only [sub_self, sub_zero] at hc
                rw [← hc]
              linarith
            have ⟨hint2, hswap2⟩ := integral_triangle_conv_le hs
              (by fun_prop : Continuous fun v => (1 + v) * Real.exp (-v / 2)) hYf_cont
              (fun v hv => mul_nonneg (by linarith) (Real.exp_pos _).le) (fun _ _ => by positivity) hk_le6
            have h1 : IZ ≤ (∫ u in (0 : ℝ)..s, (1 + u) * Real.exp (-u / 2)) * ‖z 0‖ +
                ε * ∫ u in (0 : ℝ)..s, ∫ t in (0 : ℝ)..u,
                  (1 + (u - t)) * Real.exp (-(u - t) / 2) * Yf t := by
              have hk_cont' : Continuous (fun u : ℝ => (1 + u) * Real.exp (-u / 2)) := by fun_prop
              have hmc : (∫ u in (0 : ℝ)..s, (1 + u) * Real.exp (-u / 2)) * ‖z 0‖ =
                  ∫ u in (0 : ℝ)..s, (1 + u) * Real.exp (-u / 2) * ‖z 0‖ :=
                (intervalIntegral.integral_mul_const ‖z 0‖ (fun u => (1 + u) * Real.exp (-u / 2))).symm
              rw [hmc, ← intervalIntegral.integral_const_mul,
                  ← intervalIntegral.integral_add
                    ((by fun_prop : Continuous fun u : ℝ => (1 + u) * Real.exp (-u / 2) * ‖z 0‖).intervalIntegrable 0 s)
                    (hint2.const_mul ε)]
              refine intervalIntegral.integral_mono_on hs (hZf_cont.intervalIntegrable 0 s)
                (((by fun_prop : Continuous fun u : ℝ => (1 + u) * Real.exp (-u / 2) * ‖z 0‖).intervalIntegrable 0 s).add
                  (hint2.const_mul ε))
                fun u hu => ?_
              have hz_eq : z u = toCLM (exp (u • (D_osc + ε • C_osc))) (z 0) -
                  ε • ∫ t in (0 : ℝ)..u, toCLM (exp ((u - t) • (D_osc + ε • C_osc))) (y t) := (yz_voc ε x₀ u).2
              have hn : ‖z u‖ ≤ ‖exp (u • (D_osc + ε • C_osc))‖ * ‖z 0‖ +
                  ε * ∫ t in (0 : ℝ)..u, ‖exp ((u - t) • (D_osc + ε • C_osc))‖ * ‖y t‖ := by
                have hce' : Continuous (fun t : ℝ => toCLM (exp ((u - t) • (D_osc + ε • C_osc)))) :=
                  toCLM_continuous.comp ((continuous_mat_exp_smul _).comp (continuous_const.sub continuous_id))
                calc ‖z u‖
                    ≤ ‖toCLM (exp (u • (D_osc + ε • C_osc))) (z 0)‖ +
                      ‖ε • ∫ t in (0 : ℝ)..u, toCLM (exp ((u - t) • (D_osc + ε • C_osc))) (y t)‖ := by
                        rw [hz_eq]; exact norm_sub_le _ _
                  _ ≤ ‖exp (u • (D_osc + ε • C_osc))‖ * ‖z 0‖ +
                      ε * ∫ t in (0 : ℝ)..u, ‖exp ((u - t) • (D_osc + ε • C_osc))‖ * ‖y t‖ := by
                        rw [norm_smul, Real.norm_of_nonneg hε0.le]
                        refine add_le_add (by simpa [norm_toCLM] using (toCLM _).le_opNorm (z 0))
                          (mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_integral_norm hu.1).trans
                            (intervalIntegral.integral_mono_on hu.1
                              ((hce'.clm_apply hcont_y).norm.intervalIntegrable 0 u)
                              ((hce'.norm.mul hcont_y.norm).intervalIntegrable 0 u)
                              fun t _ => by simpa [norm_toCLM] using (toCLM _).le_opNorm (y t))) hε0.le)
              have hmul := mul_le_mul_of_nonneg_left hn (Real.exp_pos (ε * u / 2)).le
              rw [mul_add, ← mul_assoc] at hmul
              have hhead := mul_le_mul_of_nonneg_right
                (norm_exp_D_plus_eps_C_weighted hε0.le hε_le1 hu.1) (norm_nonneg (z 0))
              have htail : Real.exp (ε * u / 2) * (ε * ∫ t in (0 : ℝ)..u,
                    ‖exp ((u - t) • (D_osc + ε • C_osc))‖ * ‖y t‖) ≤
                  ε * ∫ t in (0 : ℝ)..u, (1 + (u - t)) * Real.exp (-(u - t) / 2) * Yf t := by
                rw [show Real.exp (ε * u / 2) * (ε * ∫ t in (0 : ℝ)..u, _) =
                    ε * ∫ t in (0 : ℝ)..u,
                      (Real.exp (ε * (u - t) / 2) * ‖exp ((u - t) • (D_osc + ε • C_osc))‖) * Yf t by
                      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
                          ← intervalIntegral.integral_const_mul]
                      refine intervalIntegral.integral_congr fun t _ => ?_
                      have : Real.exp (ε * u / 2) = Real.exp (ε * (u - t) / 2) * Real.exp (ε * t / 2) := by
                        rw [← Real.exp_add]; congr 1; ring
                      simp only [Yf]
                      calc Real.exp (ε * u / 2) * (ε * (‖exp ((u - t) • (D_osc + ε • C_osc))‖ * ‖y t‖))
                          = ε * (Real.exp (ε * u / 2) * ‖exp ((u - t) • (D_osc + ε • C_osc))‖ * ‖y t‖) := by ring
                        _ = ε * ((Real.exp (ε * (u - t) / 2) * ‖exp ((u - t) • (D_osc + ε • C_osc))‖) *
                              (Real.exp (ε * t / 2) * ‖y t‖)) := by rw [this]; ring]
                refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hu.1 ?_ ?_ fun t ht => ?_) hε0.le
                · exact (((Real.continuous_exp.comp ((continuous_const.mul (continuous_const.sub continuous_id)).div_const 2)).mul
                    (((continuous_mat_exp_smul (D_osc + ε • C_osc)).comp (continuous_const.sub continuous_id)).norm)).mul hYf_cont).intervalIntegrable 0 u
                · exact (((continuous_const.add (continuous_const.sub continuous_id)).mul
                    (Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.div_const 2))).mul hYf_cont).intervalIntegrable 0 u
                · exact mul_le_mul_of_nonneg_right
                    (norm_exp_D_plus_eps_C_weighted hε0.le hε_le1 (sub_nonneg.mpr ht.2)) (by positivity)
              exact hmul.trans (add_le_add hhead htail)
            have hI : IZ ≤ 6 * ‖z 0‖ + 6 * ε * IY := by
              linarith [h1, mul_le_mul_of_nonneg_right hk_le6 (norm_nonneg (z 0)),
                        mul_le_mul_of_nonneg_left hswap2 hε0.le]
            nlinarith [norm_nonneg (z 0), hIY_le,
              show 0 ≤ IZ from intervalIntegral.integral_nonneg hs fun u _ => by positivity]
          have hY_unif : ∀ u ∈ Set.Icc (0 : ℝ) s,
              Real.exp (ε * u / 2) * ‖y u‖ ≤ (9 / 8) * ε * (12 * ‖z 0‖) := fun u hu => by
            refine (hY_int u hu.1).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            have : ∫ t in (0 : ℝ)..u, Zf t ≤ IZ :=
              intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
                (Eventually.of_forall fun t => by positivity) (hZf_cont.intervalIntegrable 0 s)
            exact this.trans hIZ_le
          have hint_bd : ∫ u in (0 : ℝ)..s, (1 + (s - u)) * Real.exp (-(s - u) / 2) *
                (Real.exp (ε * u / 2) * ‖y u‖) ≤ 6 * ((9 / 8) * ε * (12 * ‖z 0‖)) := by
            have h1 : ∫ u in (0 : ℝ)..s, (1 + (s - u)) * Real.exp (-(s - u) / 2) *
                  (Real.exp (ε * u / 2) * ‖y u‖) ≤
                (∫ u in (0 : ℝ)..s, (1 + (s - u)) * Real.exp (-(s - u) / 2)) *
                  ((9 / 8) * ε * (12 * ‖z 0‖)) := by
              rw [← intervalIntegral.integral_mul_const]
              refine intervalIntegral.integral_mono_on hs
                ((((continuous_const.add (continuous_const.sub continuous_id)).mul
                  (Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.div_const 2))).mul
                  hYf_cont).intervalIntegrable 0 s)
                ((((continuous_const.add (continuous_const.sub continuous_id)).mul
                  (Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg.div_const 2))).mul
                  continuous_const).intervalIntegrable 0 s)
                fun u hu => mul_le_mul_of_nonneg_left (hY_unif u hu)
                  (mul_nonneg (by linarith [sub_nonneg.mpr hu.2]) (Real.exp_pos _).le)
            exact h1.trans (mul_le_mul_of_nonneg_right (kernel_integral_le hs) (by positivity))
          calc Real.exp (ε * s / 2) * (ε * ‖∫ u in (0 : ℝ)..s, _‖)
              ≤ ε * (6 * ((9 / 8) * ε * (12 * ‖z 0‖))) :=
                hw.trans (mul_le_mul_of_nonneg_left hint_bd hε0.le)
            _ = 81 * ε ^ 2 * ‖z 0‖ := by ring
            _ ≤ 81 * Real.sqrt 2 * ε ^ 2 * ‖v‖ := by nlinarith [hz0_norm, sq_nonneg ε]
      have hmul := mul_le_mul_of_nonneg_left hw_final (Real.exp_pos (-ε * s / 2)).le
      rw [← mul_assoc, ← Real.exp_add, show -ε * s / 2 + ε * s / 2 = 0 by ring,
          Real.exp_zero, one_mul] at hmul
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hnorm_le_zerr.trans hbound_vec) 2
    rwa [norm_sq_toCLM]

/-! ### Proposition 3.3: `exponent K_osc ε = q_aux ε` for `0 < ε ≤ 1/256` -/

lemma one_sub_one_add_exp_neg_bounds {s : ℝ} (hs : 0 ≤ s) :
    min (s ^ 2) 1 / (2 * Real.exp 1) ≤ 1 - (1 + s) * Real.exp (-s) ∧
    1 - (1 + s) * Real.exp (-s) ≤ s ^ 2 / 2 := by
  have hd : ∀ u : ℝ, HasDerivAt (fun t : ℝ => 1 - (1 + t) * Real.exp (-t)) (u * Real.exp (-u)) u := fun u => by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 u := (hasDerivAt_id u).const_add 1
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    convert (hasDerivAt_const u (1 : ℝ)).sub (h1.mul h2) using 1; ring
  have hftc : ∀ a : ℝ, 1 - (1 + a) * Real.exp (-a) = ∫ u in (0 : ℝ)..a, u * Real.exp (-u) := fun a => by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((by fun_prop : Continuous fun u : ℝ => u * Real.exp (-u)).intervalIntegrable 0 a)
    simpa using this.symm
  constructor
  · let a := min s 1
    have ha0 : 0 ≤ a := le_min hs zero_le_one
    have ha1 : a ≤ 1 := min_le_right _ _
    have has : a ≤ s := min_le_left _ _
    have hmono : 1 - (1 + a) * Real.exp (-a) ≤ 1 - (1 + s) * Real.exp (-s) := by
      rw [hftc a, hftc s]
      exact intervalIntegral.integral_mono_interval le_rfl ha0 has
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            exact mul_nonneg (by linarith [hu.1, ha0]) (Real.exp_pos _).le)
        ((by fun_prop : Continuous fun u : ℝ => u * Real.exp (-u)).intervalIntegrable 0 s)
    have hint_id : ∀ b : ℝ, ∫ u in (0 : ℝ)..b, u = b ^ 2 / 2 := fun b => by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => by simpa [mul_div_cancel_left₀] using (hasDerivAt_pow 2 u).div_const 2)
        (continuous_id.intervalIntegrable 0 b)
      simpa using this
    have hlow : a ^ 2 / (2 * Real.exp 1) ≤ ∫ u in (0 : ℝ)..a, u * Real.exp (-u) := by
      have h1 : ∫ u in (0 : ℝ)..a, u * Real.exp (-1) ≤ ∫ u in (0 : ℝ)..a, u * Real.exp (-u) :=
        intervalIntegral.integral_mono_on ha0
          ((by fun_prop : Continuous fun u : ℝ => u * Real.exp (-1)).intervalIntegrable 0 a)
          ((by fun_prop : Continuous fun u : ℝ => u * Real.exp (-u)).intervalIntegrable 0 a)
          fun u hu => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu.2])) hu.1
      have h2 : ∫ u in (0 : ℝ)..a, u * Real.exp (-1) = a ^ 2 / (2 * Real.exp 1) := by
        rw [intervalIntegral.integral_mul_const, hint_id a, Real.exp_neg]; ring
      linarith
    have ha2 : min (s ^ 2) 1 = a ^ 2 := by
      rcases le_or_gt s 1 with h | h
      · simp [a, min_eq_left h, min_eq_left (by nlinarith : s ^ 2 ≤ 1)]
      · simp [a, min_eq_right h.le, min_eq_right (by nlinarith : 1 ≤ s ^ 2)]
    rw [ha2]
    exact hlow.trans (by rw [← hftc a]; exact hmono)
  · rw [hftc s]
    have h1 : ∫ u in (0 : ℝ)..s, u * Real.exp (-u) ≤ ∫ u in (0 : ℝ)..s, u :=
      intervalIntegral.integral_mono_on hs
        ((by fun_prop : Continuous fun u : ℝ => u * Real.exp (-u)).intervalIntegrable 0 s)
        (continuous_id.intervalIntegrable 0 s)
        fun u hu => mul_le_of_le_one_right hu.1 (Real.exp_le_one_iff.mpr (by linarith [hu.1]))
    have h2 : ∫ u in (0 : ℝ)..s, u = s ^ 2 / 2 := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => by simpa [mul_div_cancel_left₀] using (hasDerivAt_pow 2 u).div_const 2)
        (continuous_id.intervalIntegrable 0 s)
      simpa using this
    linarith

lemma eps_coeff_lt_inv_two_e {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 256) :
    243 * Real.sqrt 2 * ε * Real.sqrt ε < 1 / (2 * Real.exp 1) := by
  have hsε : Real.sqrt ε ≤ 1 / 16 := by
    have := Real.sqrt_le_sqrt hε1
    have h16 : Real.sqrt (1 / 256 : ℝ) = 1 / 16 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
    rwa [h16] at this
  have hs2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hL : 243 * Real.sqrt 2 * ε * Real.sqrt ε < 1 / 8 := by
    have hprod : ε * Real.sqrt ε ≤ 1 / 4096 := by
      have := mul_le_mul hε1 hsε (Real.sqrt_nonneg _) (by norm_num)
      linarith
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg ε]
  have hR : 1 / 8 < 1 / (2 * Real.exp 1) := by
    have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    rw [one_div_lt_one_div (by norm_num) (by positivity)]
    linarith
  exact hL.trans hR

private lemma physical_eq_conj (ε : ℝ) (hε : ε ≠ 0) (j : Mode 56) (hj : j ∈ K_osc) (u : ℝ) :
    T_yz * exp (u • physical ε j) * T_yz_inv = Ψ_yz ε (u / ε) := by
  have hrat1 : RationalEntries (1 : Mat 14) := fun i j => by
    by_cases h : i = j
    · subst h; exact ⟨1, by simp [Matrix.one_apply]⟩
    · exact ⟨0, by simp [Matrix.one_apply, h]⟩
  have hFG : F j = blk2 0 0 D_osc D_osc ∧ G j = blk2 (C_osc - 1) C_osc 0 0 := by
    rcases hj with rfl | rfl
    · exact (model_props_mode 1 hrat1 (mul_one 1)).2.2.2.2.2.2.2.2.2
    · exact (model_props_mode Q_aux rationalEntries_Q_aux Q_aux_idem).2.2.2.2.2.2.2.2.2
  have heq : u • physical ε j = (u / ε) • (blk2 0 0 D_osc D_osc + ε • blk2 (C_osc - 1) C_osc 0 0) := by
    rw [physical, hFG.1, hFG.2, smul_add, smul_add, smul_smul, smul_smul,
        show u * ε⁻¹ = u / ε by rw [div_eq_mul_inv],
        show (u / ε) * ε = u by field_simp [hε]]
  rw [heq, T_yz_conj_exp]

private lemma reset_flow_conj (ε : ℝ) (hε : ε ≠ 0) (j : Mode 56) (hj : j ∈ K_osc) (u : ℝ) :
    T_yz * (R j * exp (u • physical ε j)) * T_yz_inv =
      I_diag * (if j = mode0 then (1 : Mat 14) else Q_aux) * P_z2 * Ψ_yz ε (u / ε) := by
  have hR : R j = mkReset (if j = mode0 then (1 : Mat 14) else Q_aux) := by
    rcases hj with rfl | rfl
    · simp [mode0, R₀_osc]
    · have hne : mode1 ≠ mode0 := mode0_ne_mode1.symm
      rw [if_neg hne]; rfl
  rw [hR, show T_yz * (mkReset _ * exp (u • physical ε j)) * T_yz_inv =
      (T_yz * mkReset _ * T_yz_inv) * (T_yz * exp (u • physical ε j) * T_yz_inv) by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc T_yz_inv T_yz _, T_yz_inv_mul, Matrix.one_mul],
      T_yz_conj_mkReset, physical_eq_conj ε hε j hj u]

private def stepQ (j : Mode 56) : Mat 14 := if j = mode0 then 1 else Q_aux

/-- Upper bound of Proposition 3.3: `exponent K_osc ε ≤ q_aux ε` for `0 < ε ≤ 1/256`. -/
lemma exponent_K_osc_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 256) :
    exponent K_osc ε ≤ (q_aux ε : EReal) := by
  have hε_le1 : ε ≤ 1 := by linarith
  obtain ⟨N, hN_eq, hN_add, hN_smul, hN_Q, hN_B⟩ := exists_aux_norm hε0 hε_le1
  have ⟨hΨ_bd, hlift⟩ := flow_and_lift_estimate hε0 hε1
  -- Single-step contraction in `N`: `N (Q_i * T_osc ε s v) ≤ exp (q_aux ε * ε * s) * N v`
  have hstep : ∀ (j : Mode 56) (s : ℝ), 0 ≤ s → ∀ v : EuclideanSpace ℝ (Fin 14),
      N (toCLM (stepQ j * T_osc ε s) v) ≤ Real.exp (q_aux ε * ε * s) * N v := by
    intro j s hs v
    have hNQ : ∀ w, N (toCLM (stepQ j) w) ≤ N w := fun w => by
      unfold stepQ; split_ifs
      · simp [toCLM_one]
      · exact hN_Q w
    rw [toCLM_mul, ContinuousLinearMap.mul_apply]
    refine (hNQ _).trans ?_
    let c := (1 + s) * Real.exp (-s)
    let E := T_osc ε s - c • exp (s • B_aux ε)
    have hsplit : toCLM (T_osc ε s) v = c • toCLM (exp (s • B_aux ε)) v + toCLM E v := by
      simp [E, c, toCLM_sub, toCLM_smul]
    rw [hsplit]
    have hc_nn : 0 ≤ c := by positivity
    have h1 : N (c • toCLM (exp (s • B_aux ε)) v) ≤ c * Real.exp (q_aux ε * ε * s) * N v := by
      rw [hN_smul, abs_of_nonneg hc_nn]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hN_B s hs v) hc_nn
    have h2 : N (toCLM E v) ≤ (1 - c) * Real.exp (q_aux ε * ε * s) * N v := by
      have hE_n : ‖E‖ ≤ 81 * Real.sqrt 2 * ε ^ 2 * Real.exp (-ε * s / 2) * min (s ^ 2) 1 := hlift s hs
      have hNE : N (toCLM E v) ≤ 3 * (Real.sqrt ε)⁻¹ * ‖E‖ * N v := by
        calc N (toCLM E v) ≤ 3 * (Real.sqrt ε)⁻¹ * ‖toCLM E v‖ := (hN_eq _).2
          _ ≤ 3 * (Real.sqrt ε)⁻¹ * (‖E‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (by simpa [norm_toCLM] using (toCLM E).le_opNorm v) (by positivity)
          _ ≤ 3 * (Real.sqrt ε)⁻¹ * (‖E‖ * N v) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hN_eq v).1 (norm_nonneg E)) (by positivity)
          _ = 3 * (Real.sqrt ε)⁻¹ * ‖E‖ * N v := by ring
      have hcoeff : 3 * (Real.sqrt ε)⁻¹ * (81 * Real.sqrt 2 * ε ^ 2 * min (s ^ 2) 1) ≤ 1 - c := by
        have heps_eq : 3 * (Real.sqrt ε)⁻¹ * (81 * Real.sqrt 2 * ε ^ 2) =
            243 * Real.sqrt 2 * ε * Real.sqrt ε := by
          have hs : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε0.le).symm
          have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε0).ne'
          calc 3 * (Real.sqrt ε)⁻¹ * (81 * Real.sqrt 2 * ε ^ 2)
              = 243 * Real.sqrt 2 * ε * (ε * (Real.sqrt ε)⁻¹) := by ring
            _ = 243 * Real.sqrt 2 * ε * (Real.sqrt ε * Real.sqrt ε * (Real.sqrt ε)⁻¹) := by rw [← hs]
            _ = 243 * Real.sqrt 2 * ε * Real.sqrt ε := by rw [mul_inv_cancel_right₀ hne]
        have hmin_nn : 0 ≤ min (s ^ 2) 1 := le_min (sq_nonneg s) zero_le_one
        calc 3 * (Real.sqrt ε)⁻¹ * (81 * Real.sqrt 2 * ε ^ 2 * min (s ^ 2) 1)
            = (243 * Real.sqrt 2 * ε * Real.sqrt ε) * min (s ^ 2) 1 := by rw [← heps_eq]; ring
          _ ≤ (1 / (2 * Real.exp 1)) * min (s ^ 2) 1 :=
              mul_le_mul_of_nonneg_right (eps_coeff_lt_inv_two_e hε0 hε1).le hmin_nn
          _ = min (s ^ 2) 1 / (2 * Real.exp 1) := by ring
          _ ≤ 1 - c := (one_sub_one_add_exp_neg_bounds hs).1
      have hexp_le : Real.exp (-ε * s / 2) ≤ Real.exp (q_aux ε * ε * s) :=
        Real.exp_le_exp.mpr (by nlinarith [q_aux_ge hε0, mul_nonneg hε0.le hs])
      have hNv_nn : 0 ≤ N v := (norm_nonneg v).trans (hN_eq v).1
      refine hNE.trans (mul_le_mul_of_nonneg_right ?_ hNv_nn)
      calc 3 * (Real.sqrt ε)⁻¹ * ‖E‖
          ≤ 3 * (Real.sqrt ε)⁻¹ * (81 * Real.sqrt 2 * ε ^ 2 * Real.exp (-ε * s / 2) * min (s ^ 2) 1) :=
            mul_le_mul_of_nonneg_left hE_n (by positivity)
        _ = (3 * (Real.sqrt ε)⁻¹ * (81 * Real.sqrt 2 * ε ^ 2 * min (s ^ 2) 1)) * Real.exp (-ε * s / 2) := by ring
        _ ≤ (1 - c) * Real.exp (q_aux ε * ε * s) :=
            mul_le_mul hcoeff hexp_le (Real.exp_pos _).le (by
              have := (one_sub_one_add_exp_neg_bounds hs).1
              have hmin_nn : 0 ≤ min (s ^ 2) 1 := le_min (sq_nonneg s) zero_le_one
              exact (div_nonneg hmin_nn (by positivity)).trans this)
    calc N (c • toCLM (exp (s • B_aux ε)) v + toCLM E v)
        ≤ N (c • toCLM (exp (s • B_aux ε)) v) + N (toCLM E v) := hN_add _ _
      _ ≤ c * Real.exp (q_aux ε * ε * s) * N v + (1 - c) * Real.exp (q_aux ε * ε * s) * N v :=
          add_le_add h1 h2
      _ = Real.exp (q_aux ε * ε * s) * N v := by ring
  -- Bound `product (physical ε) w` for any word `w`
  have hword_bd : ∀ w : Word K_osc,
      ‖product (physical ε) w‖ ≤
        (1800 * Real.sqrt 2 * (Real.sqrt ε)⁻¹ + 1) * Real.exp (q_aux ε * duration w) := by
    intro w
    cases w with
    | nil =>
      rw [product_nil, duration_nil, mul_zero, Real.exp_zero, mul_one, show ‖(1 : Mat 56)‖ = 1 by simp]
      linarith [show 0 ≤ 1800 * Real.sqrt 2 * (Real.sqrt ε)⁻¹ by positivity]
    | cons a rest =>
      -- Reverse induction on `rest.reverse` (peeling from the left/latest dwell)
      have hrev_ind : ∀ (L : List (K_osc × Set.Ioi (0 : ℝ))), ∃ M : Mat 14,
          T_yz * (L.map fun x => R x.1.val * exp (x.2.val • physical ε x.1.val)).prod *
            (T_yz_inv * I_diag) = I_diag * M ∧
          ∀ v : EuclideanSpace ℝ (Fin 14),
            N (toCLM M v) ≤ Real.exp (q_aux ε * (L.map fun x => x.2.val).sum) * N v := by
        intro L
        induction L with
        | nil =>
          refine ⟨1, by simp [← Matrix.mul_assoc, T_yz_mul_inv], fun v => by simp [toCLM_one]⟩
        | cons b L' ih =>
          obtain ⟨M', hM'eq, hM'bd⟩ := ih
          let M := stepQ b.1.val * T_osc ε (b.2.val / ε) * M'
          refine ⟨M, ?_, fun v => ?_⟩
          · have hconj : T_yz * (R b.1.val * exp (b.2.val • physical ε b.1.val)) * T_yz_inv =
                I_diag * stepQ b.1.val * P_z2 * Ψ_yz ε (b.2.val / ε) :=
              reset_flow_conj ε hε0.ne' b.1.val b.1.property b.2.val
            calc T_yz * ((b :: L').map fun x => R x.1.val * exp (x.2.val • physical ε x.1.val)).prod *
                    (T_yz_inv * I_diag)
                = (T_yz * (R b.1.val * exp (b.2.val • physical ε b.1.val)) * T_yz_inv) *
                    (T_yz * (L'.map fun x => R x.1.val * exp (x.2.val • physical ε x.1.val)).prod *
                      (T_yz_inv * I_diag)) := by
                    simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
                    rw [← Matrix.mul_assoc T_yz_inv T_yz _, T_yz_inv_mul, Matrix.one_mul]
              _ = (I_diag * stepQ b.1.val * P_z2 * Ψ_yz ε (b.2.val / ε)) * (I_diag * M') := by
                    rw [hconj, hM'eq]
              _ = I_diag * M := by
                    simp only [M, T_osc, Matrix.mul_assoc]
          · rw [toCLM_mul, ContinuousLinearMap.mul_apply]
            have hs1 := hstep b.1.val (b.2.val / ε) (div_nonneg b.2.property.le hε0.le) (toCLM M' v)
            rw [show q_aux ε * ε * (b.2.val / ε) = q_aux ε * b.2.val by field_simp [hε0.ne']] at hs1
            refine hs1.trans ?_
            have hmul := mul_le_mul_of_nonneg_left (hM'bd v) (Real.exp_pos (q_aux ε * b.2.val)).le
            refine hmul.trans_eq ?_
            simp only [List.map_cons, List.sum_cons, mul_add, Real.exp_add, mul_assoc]
      obtain ⟨M, hMeq, hMbd⟩ := hrev_ind rest.reverse
      have hconj_all : T_yz * product (physical ε) (a :: rest) * T_yz_inv =
          I_diag * M * stepQ a.1.val * P_z2 * Ψ_yz ε (a.2.val / ε) := by
        have hstep_a := reset_flow_conj ε hε0.ne' a.1.val a.1.property a.2.val
        calc T_yz * product (physical ε) (a :: rest) * T_yz_inv
            = (T_yz * (rest.reverse.map fun x => R x.1.val * exp (x.2.val • physical ε x.1.val)).prod *
                (T_yz_inv * I_diag)) * (stepQ a.1.val * P_z2 * Ψ_yz ε (a.2.val / ε)) := by
                simp only [product, List.reverse_cons, List.map_append, List.map_singleton,
                  List.prod_append, List.prod_singleton, Matrix.mul_assoc]
                have hmid : T_yz_inv * (I_diag * stepQ a.1.val * P_z2 * Ψ_yz ε (a.2.val / ε)) =
                    R a.1.val * exp (a.2.val • physical ε a.1.val) * T_yz_inv := by
                  have hstep' : T_yz * (R a.1.val * exp (a.2.val • physical ε a.1.val)) * T_yz_inv =
                      I_diag * stepQ a.1.val * P_z2 * Ψ_yz ε (a.2.val / ε) := hstep_a
                  rw [← hstep']; simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc T_yz_inv T_yz _, T_yz_inv_mul, Matrix.one_mul]
                simpa only [Matrix.mul_assoc] using congrArg
                  (fun Z => T_yz * (rest.reverse.map fun x =>
                    R x.1.val * exp (x.2.val • physical ε x.1.val)).prod * Z) hmid.symm
          _ = I_diag * M * stepQ a.1.val * P_z2 * Ψ_yz ε (a.2.val / ε) := by
                rw [hMeq]; simp only [Matrix.mul_assoc]
      have hM_op : ‖M‖ ≤ 3 * (Real.sqrt ε)⁻¹ * Real.exp (q_aux ε * duration rest) := by
        refine rect_opNorm_le_of_sq M (by positivity) fun v => ?_
        have h1 : ‖toCLM M v‖ ≤ 3 * (Real.sqrt ε)⁻¹ * Real.exp (q_aux ε * duration rest) * ‖v‖ := by
          calc ‖toCLM M v‖ ≤ N (toCLM M v) := (hN_eq _).1
            _ ≤ Real.exp (q_aux ε * (rest.reverse.map fun x => x.2.val).sum) * N v := hMbd v
            _ = Real.exp (q_aux ε * duration rest) * N v := by
                simp [duration, List.map_reverse, List.sum_reverse]
            _ ≤ Real.exp (q_aux ε * duration rest) * (3 * (Real.sqrt ε)⁻¹ * ‖v‖) :=
                mul_le_mul_of_nonneg_left (hN_eq v).2 (Real.exp_pos _).le
            _ = _ := by ring
        simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, toCLM,
          Matrix.toEuclideanLin, Matrix.mulVec, dotProduct] using pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hQa_n : ‖stepQ a.1.val‖ ≤ 3 := by
        unfold stepQ; split_ifs
        · simp
        · calc ‖Q_aux‖ = ‖J_aux * H_aux‖ := rfl
            _ ≤ ‖J_aux‖ * ‖H_aux‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ Real.sqrt 3 * Real.sqrt 3 := mul_le_mul norm_J_aux_le norm_H_aux_le (norm_nonneg _) (Real.sqrt_nonneg _)
            _ = 3 := Real.mul_self_sqrt (by norm_num)
      have hΨa_n : ‖Ψ_yz ε (a.2.val / ε)‖ ≤ 15 * Real.exp (q_aux ε * a.2.val) := by
        refine (hΨ_bd (a.2.val / ε) (div_nonneg a.2.property.le hε0.le)).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have : -ε * (a.2.val / ε) / 2 = -(1 / 2) * a.2.val := by field_simp [hε0.ne']
        rw [this]; nlinarith [q_aux_ge hε0, a.2.property.out]
      have hprod_eq : product (physical ε) (a :: rest) =
          T_yz_inv * (I_diag * M * stepQ a.1.val * P_z2 * Ψ_yz ε (a.2.val / ε)) * T_yz := by
        rw [← hconj_all]
        have h1 : T_yz_inv * (T_yz * product (physical ε) (a :: rest) * T_yz_inv) * T_yz =
            (T_yz_inv * T_yz) * product (physical ε) (a :: rest) * (T_yz_inv * T_yz) := by
          simp only [Matrix.mul_assoc]
        rw [h1, T_yz_inv_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hprod_eq]
      have h1 := Matrix.l2_opNorm_mul (T_yz_inv * (I_diag * M * stepQ a.1.val * P_z2 * Ψ_yz ε (a.2.val / ε))) T_yz
      have h2 := Matrix.l2_opNorm_mul T_yz_inv (I_diag * M * stepQ a.1.val * P_z2 * Ψ_yz ε (a.2.val / ε))
      have h3 := Matrix.l2_opNorm_mul (I_diag * M * stepQ a.1.val * P_z2) (Ψ_yz ε (a.2.val / ε))
      have h4 := Matrix.l2_opNorm_mul (I_diag * M * stepQ a.1.val) P_z2
      have h5 := Matrix.l2_opNorm_mul (I_diag * M) (stepQ a.1.val)
      have h6 := Matrix.l2_opNorm_mul I_diag M
      have hchain : ‖T_yz_inv * (I_diag * M * stepQ a.1.val * P_z2 * Ψ_yz ε (a.2.val / ε)) * T_yz‖ ≤
          2 * (Real.sqrt 2 * (3 * (Real.sqrt ε)⁻¹ * Real.exp (q_aux ε * duration rest)) * 3 * 1 *
            (15 * Real.exp (q_aux ε * a.2.val))) * 2 := by
        refine h1.trans (mul_le_mul (h2.trans (mul_le_mul norm_T_yz_inv_le
          (h3.trans (mul_le_mul (h4.trans (mul_le_mul (h5.trans (mul_le_mul
            (h6.trans (mul_le_mul norm_I_diag_le hM_op (norm_nonneg _) (by positivity)))
            hQa_n (norm_nonneg _) (by positivity))) norm_P_z2_le (norm_nonneg _) (by positivity)))
            hΨa_n (norm_nonneg _) (by positivity))) (norm_nonneg _) (by norm_num)))
          norm_T_yz_le (norm_nonneg _) (by positivity))
      refine hchain.trans ?_
      have hdur : duration (a :: rest) = a.2.val + duration rest := duration_cons a rest
      rw [hdur, mul_add, Real.exp_add]
      have : 2 * (Real.sqrt 2 * (3 * (Real.sqrt ε)⁻¹ * Real.exp (q_aux ε * duration rest)) * 3 * 1 *
            (15 * Real.exp (q_aux ε * a.2.val))) * 2 =
          540 * Real.sqrt 2 * (Real.sqrt ε)⁻¹ * (Real.exp (q_aux ε * a.2.val) * Real.exp (q_aux ε * duration rest)) := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith [show 0 ≤ Real.sqrt 2 * (Real.sqrt ε)⁻¹ by positivity]
  -- Apply `exponent_le_of_bound` with uniform constant `C(ε)`
  let C_tot : ℝ := 60 * (1800 * Real.sqrt 2 * (Real.sqrt ε)⁻¹ + 1)
  refine exponent_le_of_bound (C := C_tot) (by positivity) fun t _ X hX => ?_
  obtain ⟨w, j, hj, u, hu, hdur, rfl⟩ := hX
  have htail : ‖exp (u • physical ε j)‖ ≤ 60 * Real.exp (q_aux ε * u) := by
    have heq : exp (u • physical ε j) = T_yz_inv * Ψ_yz ε (u / ε) * T_yz := by
      rw [← physical_eq_conj ε hε0.ne' j hj u]
      have h1 : T_yz_inv * (T_yz * exp (u • physical ε j) * T_yz_inv) * T_yz =
          (T_yz_inv * T_yz) * exp (u • physical ε j) * (T_yz_inv * T_yz) := by
        simp only [Matrix.mul_assoc]
      rw [h1, T_yz_inv_mul, Matrix.one_mul, Matrix.mul_one]
    rw [heq]
    have h1 := (Matrix.l2_opNorm_mul (T_yz_inv * Ψ_yz ε (u / ε)) T_yz).trans
      (mul_le_mul ((Matrix.l2_opNorm_mul T_yz_inv (Ψ_yz ε (u / ε))).trans
        (mul_le_mul norm_T_yz_inv_le (hΨ_bd (u / ε) (div_nonneg hu hε0.le))
          (norm_nonneg _) (by norm_num))) norm_T_yz_le (norm_nonneg _) (by positivity))
    refine h1.trans ?_
    have : -ε * (u / ε) / 2 = -(1 / 2) * u := by field_simp [hε0.ne']
    rw [this]
    have hexp := Real.exp_le_exp.mpr (by nlinarith [q_aux_ge hε0, hu] : -(1 / 2) * u ≤ q_aux ε * u)
    nlinarith
  calc ‖exp (u • physical ε j) * product (physical ε) w‖
      ≤ ‖exp (u • physical ε j)‖ * ‖product (physical ε) w‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (60 * Real.exp (q_aux ε * u)) *
        ((1800 * Real.sqrt 2 * (Real.sqrt ε)⁻¹ + 1) * Real.exp (q_aux ε * duration w)) :=
        mul_le_mul htail (hword_bd w) (norm_nonneg _) (by positivity)
    _ = C_tot * Real.exp (q_aux ε * t) := by
        simp only [C_tot]
        have he : Real.exp (q_aux ε * u) * Real.exp (q_aux ε * duration w) = Real.exp (q_aux ε * t) := by
          rw [← Real.exp_add, show q_aux ε * u + q_aux ε * duration w = q_aux ε * (duration w + u) by ring, hdur]
        calc 60 * Real.exp (q_aux ε * u) * ((1800 * Real.sqrt 2 * (Real.sqrt ε)⁻¹ + 1) * Real.exp (q_aux ε * duration w))
            = 60 * (1800 * Real.sqrt 2 * (Real.sqrt ε)⁻¹ + 1) * (Real.exp (q_aux ε * u) * Real.exp (q_aux ε * duration w)) := by ring
          _ = 60 * (1800 * Real.sqrt 2 * (Real.sqrt ε)⁻¹ + 1) * Real.exp (q_aux ε * t) := by rw [he]

/-- Lower bound of Proposition 3.3: `q_aux ε ≤ exponent K_osc ε` for `0 < ε ≤ 1/256`. -/
lemma q_aux_le_exponent_K_osc {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 256) :
    (q_aux ε : EReal) ≤ exponent K_osc ε := by
  have ⟨_, hlift⟩ := flow_and_lift_estimate hε0 hε1
  have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  let S : Mat 2 := Matrix.of ![![Real.sqrt ε, 0], ![0, 1]]
  let Sinv : Mat 2 := Matrix.of ![![(Real.sqrt ε)⁻¹, 0], ![0, 1]]
  have hSSinv : S * Sinv = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [S, Sinv, Matrix.one_apply, mul_inv_cancel₀ hsq.ne']
  have hSinvS : Sinv * S = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [S, Sinv, Matrix.one_apply, inv_mul_cancel₀ hsq.ne']
  have hS_n : ‖S‖ ≤ 1 := by
    refine rect_opNorm_le_of_sq S zero_le_one fun ξ => ?_
    rw [one_mul, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, S, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_pow, zero_mul, add_zero, zero_add, one_mul]
    rw [Real.sq_sqrt hε0.le]; nlinarith [sq_nonneg (ξ.ofLp 0)]
  have hSinv_n : ‖Sinv‖ ≤ (Real.sqrt ε)⁻¹ := by
    have hinv_ge1 : 1 ≤ (Real.sqrt ε)⁻¹ :=
      one_le_inv₀ hsq |>.mpr (by simpa using Real.sqrt_le_sqrt (by linarith : ε ≤ 1))
    refine rect_opNorm_le_of_sq Sinv (by positivity) fun ξ => ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Sinv, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_pow, zero_mul, add_zero, zero_add, one_mul]
    nlinarith [sq_nonneg (ξ.ofLp 1), show 1 ≤ (Real.sqrt ε)⁻¹ ^ 2 by nlinarith]
  -- Helper: `‖T_osc ε h‖ ≤ 1` and `‖T_osc ε h - exp (h • B_aux ε)‖ ≤ h^2` for `h ≥ 0`
  have hT_pert : ∀ h : ℝ, 0 ≤ h →
      ‖T_osc ε h‖ ≤ 1 ∧ ‖T_osc ε h - exp (h • B_aux ε)‖ ≤ h ^ 2 := fun h hh => by
    let c := (1 + h) * Real.exp (-h)
    have hc_le1 : c ≤ 1 := by
      rw [show c = (1 + h) * Real.exp (-h) from rfl, Real.exp_neg]
      exact (mul_inv_le_iff₀ (Real.exp_pos h)).mpr (by linarith [Real.add_one_le_exp h])
    have hc_nn : 0 ≤ c := by positivity
    have hE_le : ‖T_osc ε h - c • exp (h • B_aux ε)‖ ≤ min (h ^ 2) 1 / (2 * Real.exp 1) := by
      refine (hlift h hh).trans ?_
      have h1 : 81 * Real.sqrt 2 * ε ^ 2 ≤ 1 / (2 * Real.exp 1) := by
        have hlt := eps_coeff_lt_inv_two_e hε0 hε1
        have hsq_le : Real.sqrt ε ≤ 1 / 16 := by
          have := Real.sqrt_le_sqrt hε1
          have h16 : Real.sqrt (1 / 256 : ℝ) = 1 / 16 := by
            rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
          rwa [h16] at this
        have hcmp : 81 * Real.sqrt 2 * ε ^ 2 ≤ 243 * Real.sqrt 2 * ε * Real.sqrt ε := by
          have hεs : ε ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le (by nlinarith [hε0, hε1])
          calc 81 * Real.sqrt 2 * ε ^ 2
              = 81 * Real.sqrt 2 * ε * ε := by ring
            _ ≤ 81 * Real.sqrt 2 * ε * Real.sqrt ε :=
                mul_le_mul_of_nonneg_left hεs (by positivity)
            _ ≤ 243 * Real.sqrt 2 * ε * Real.sqrt ε := by
                have : 0 ≤ Real.sqrt 2 * ε * Real.sqrt ε := by positivity
                linarith
        linarith
      have h2 : Real.exp (-ε * h / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hmin_nn : 0 ≤ min (h ^ 2) 1 := le_min (sq_nonneg h) zero_le_one
      calc 81 * Real.sqrt 2 * ε ^ 2 * Real.exp (-ε * h / 2) * min (h ^ 2) 1
          ≤ (1 / (2 * Real.exp 1)) * 1 * min (h ^ 2) 1 := by
            gcongr
        _ = min (h ^ 2) 1 / (2 * Real.exp 1) := by ring
    have hB_le1 : ‖exp (h • B_aux ε)‖ ≤ 1 :=
      (norm_exp_B_aux_le hε0.le (by linarith) hh).trans (Real.exp_le_one_iff.mpr (by nlinarith))
    have hb := one_sub_one_add_exp_neg_bounds hh
    constructor
    · have htri := norm_add_le (c • exp (h • B_aux ε)) (T_osc ε h - c • exp (h • B_aux ε))
      rw [add_sub_cancel, norm_smul, Real.norm_of_nonneg hc_nn] at htri
      have h1 : c * ‖exp (h • B_aux ε)‖ ≤ c := mul_le_of_le_one_right hc_nn hB_le1
      linarith [hb.1]
    · have hsplit : T_osc ε h - exp (h • B_aux ε) =
          (T_osc ε h - c • exp (h • B_aux ε)) + (c - 1) • exp (h • B_aux ε) := by
        simp [sub_smul]
      rw [hsplit]
      have htri := norm_add_le (T_osc ε h - c • exp (h • B_aux ε)) ((c - 1) • exp (h • B_aux ε))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith : c - 1 ≤ 0)] at htri
      have h2 : (1 - c) * ‖exp (h • B_aux ε)‖ ≤ 1 - c := mul_le_of_le_one_right (by linarith) hB_le1
      have h3 : min (h ^ 2) 1 / (2 * Real.exp 1) ≤ h ^ 2 / 2 := by
        have hmin : min (h ^ 2) 1 ≤ h ^ 2 := min_le_left _ _
        have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sq_nonneg h]
      linarith [hb.2]
  -- Telescoping bound `‖A^n - B^n‖ ≤ n * ‖A - B‖` for contractions
  have hpow_diff : ∀ (A B : Mat 14) (n : ℕ), ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
      ‖A ^ n - B ^ n‖ ≤ (n : ℝ) * ‖A - B‖ := fun A B n hA hB => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : A ^ (n + 1) - B ^ (n + 1) = (A - B) * A ^ n + B * (A ^ n - B ^ n) := by
        simp [pow_succ', mul_sub, sub_mul]
      rw [hsplit]
      have hAn' : ‖A ^ n‖ ≤ 1 := by
        clear hsplit ih; induction n with
        | zero => simp
        | succ k ihk => rw [pow_succ]; exact (Matrix.l2_opNorm_mul _ _).trans (by nlinarith [norm_nonneg (A ^ k), norm_nonneg A])
      have h1 := (norm_add_le _ _).trans (add_le_add
        ((Matrix.l2_opNorm_mul (A - B) (A ^ n)).trans (mul_le_of_le_one_right (norm_nonneg _) hAn'))
        ((Matrix.l2_opNorm_mul B (A ^ n - B ^ n)).trans (mul_le_of_le_one_left (norm_nonneg _) hB)))
      push_cast; linarith
  -- Helper: if `r ≥ 0` and `r ^ k ≤ ‖y ^ k‖` for all `k`, then `r ≤ gelfandRadius y`
  have hrad_of_pow : ∀ {r : ℝ} (hr : 0 ≤ r) {R : Type} [NormedRing R] (y : R),
      (∀ k : ℕ, r ^ k ≤ ‖y ^ k‖) → r ≤ gelfandRadius y := by
    intro r hr R _ y hpow
    have h1 : gelfandRadius (r : ℂ) ≤ gelfandRadius y :=
      gelfandRadius_le_of_norm_pow_le 1 fun k => by
        rw [one_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]; exact hpow k
    have h2 : r ≤ gelfandRadius (r : ℂ) := by
      have hsp : (r : ℂ) ∈ spectrum ℂ (r : ℂ) := by simp [spectrum.mem_iff]
      rw [← ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg _),
        ← spectrum.spectralRadius_eq_gelfandRadius, spectralRadius_eq_of_unital]
      have hle : (↑‖(r : ℂ)‖₊ : ℝ≥0∞) ≤ ⨆ z ∈ spectrum ℂ (r : ℂ), (↑‖z‖₊ : ℝ≥0∞) :=
        le_biSup (fun z : ℂ => (↑‖z‖₊ : ℝ≥0∞)) hsp
      have heq : ENNReal.ofReal r = (↑‖(r : ℂ)‖₊ : ℝ≥0∞) := by
        rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hr]
        congr 1; apply Subtype.ext
        change r = ‖(r : ℂ)‖
        rw [Complex.norm_real, Real.norm_of_nonneg hr]
      exact heq.trans_le hle
    exact h2.trans h1
  -- Direct lower bound via `SwitchedDAE.radius_lower` for ALL `s > 0`
  have hs_le : ∀ s : ℝ, 0 < s →
      ((q_aux_fun ε s - 1 / 8 : ℝ) : EReal) ≤ exponent K_osc ε := fun s hs => by
    have ha_pos : 0 < 1 - s * Real.exp (-2 * s) := one_sub_s_exp_neg_two_pos hs
    let a := 1 - s * Real.exp (-2 * s)
    let b := Real.sqrt ε * s * Real.exp (-s) * Real.cos (s / 8)
    let r₀ := Real.exp (-ε * s / 8) * (a + |b|)
    have hr₀_pos : 0 < r₀ := mul_pos (Real.exp_pos _) (by linarith [abs_nonneg b])
    let M₀ : Mat 2 := S * (H_aux * exp (s • B_aux ε) * J_aux) * Sinv
    have hM₀_eq : M₀ = Real.exp (-ε * s / 8) • (Matrix.of ![![a, b], ![b, a]] : Mat 2) := by
      change S * (H_aux * exp (s • B_aux ε) * J_aux) * Sinv = _
      rw [compressed_eq, Matrix.mul_smul, Matrix.smul_mul]
      congr 1; ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [S, Sinv, a, b, Fin.isValue]
      · field_simp [hsq.ne']
      · ring
      · have hε_eq : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε0.le).symm
        calc ε * s * Real.exp (-s) * Real.cos (s / 8) * (Real.sqrt ε)⁻¹
            = (Real.sqrt ε * Real.sqrt ε) * (Real.sqrt ε)⁻¹ * (s * Real.exp (-s) * Real.cos (s / 8)) := by
                rw [← hε_eq]; ring
          _ = Real.sqrt ε * (Real.sqrt ε * (Real.sqrt ε)⁻¹) * (s * Real.exp (-s) * Real.cos (s / 8)) := by ring
          _ = Real.sqrt ε * s * Real.exp (-s) * Real.cos (s / 8) := by
                rw [mul_inv_cancel₀ hsq.ne', mul_one]; ring
    -- Exact eigenvector `v = (1, sign b)` shows `r₀ ≤ gelfandRadius (toCLM M₀)`
    have hM₀_rad : r₀ ≤ gelfandRadius (toCLM M₀) := by
      let σ : ℝ := if 0 ≤ b then 1 else -1
      have hσb : b * σ = |b| := by
        by_cases hb : 0 ≤ b
        · simp [σ, hb, abs_of_nonneg hb]
        · push Not at hb; simp [σ, hb.not_ge, abs_of_neg hb]
      have hσb' : b = |b| * σ := by
        by_cases hb : 0 ≤ b
        · simp [σ, hb, abs_of_nonneg hb]
        · push Not at hb; simp [σ, hb.not_ge, abs_of_neg hb]
      let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, σ]
      have hv_ne : v ≠ 0 := fun hv => by
        have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u.ofLp 0) hv; simp [v] at this
      have hv_eig : toCLM M₀ v = r₀ • v := by
        ext i; fin_cases i
        · change (M₀ *ᵥ ![1, σ]) 0 = r₀ * 1
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, hM₀_eq, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
            r₀, Fin.isValue]
          rw [mul_one, mul_one, mul_assoc, hσb]; ring
        · change (M₀ *ᵥ ![1, σ]) 1 = r₀ * σ
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, hM₀_eq, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
            r₀, Fin.isValue]
          have hσ2 : σ * σ = 1 := by by_cases hb : 0 ≤ b <;> simp [σ, hb]
          calc Real.exp (-ε * s / 8) * b * 1 + Real.exp (-ε * s / 8) * a * σ
              = Real.exp (-ε * s / 8) * (|b| * σ) + Real.exp (-ε * s / 8) * a * σ := by rw [← hσb']; ring
            _ = Real.exp (-ε * s / 8) * (a + |b|) * σ := by ring
      have hpow_v : ∀ k : ℕ, ((toCLM M₀) ^ k) v = r₀ ^ k • v := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, hv_eig, smul_smul, pow_succ]
      have hnorm_k : ∀ k : ℕ, r₀ ^ k ≤ ‖(toCLM M₀) ^ k‖ := fun k => by
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        have h1 := ((toCLM M₀) ^ k).le_opNorm v
        rw [hpow_v k, norm_smul, Real.norm_of_nonneg (pow_nonneg hr₀_pos.le k)] at h1
        exact le_of_mul_le_mul_right h1 hv_pos
      exact hrad_of_pow hr₀_pos.le (toCLM M₀) hnorm_k
    -- `Mn n := S * (H_aux * T_osc ε (s / (n+1))^(n+1) * J_aux) * Sinv → M₀`
    let Mn (n : ℕ) : Mat 2 := S * (H_aux * T_osc ε (s / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) * J_aux) * Sinv
    have hMn_lim : Tendsto Mn atTop (𝓝 M₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun n : ℕ => 3 * (Real.sqrt ε)⁻¹ * s ^ 2 / ((n + 1 : ℕ) : ℝ))
        (fun _ => norm_nonneg _) (fun n => ?_) ?_
      · let h := s / ((n + 1 : ℕ) : ℝ)
        have hh : 0 ≤ h := div_nonneg hs.le (by positivity)
        have ⟨hT1, hTe⟩ := hT_pert h hh
        have hB1 : ‖exp (h • B_aux ε)‖ ≤ 1 :=
          (norm_exp_B_aux_le hε0.le (by linarith) hh).trans (Real.exp_le_one_iff.mpr (by nlinarith))
        have hBn : exp (s • B_aux ε) = (exp (h • B_aux ε)) ^ (n + 1) := by
          rw [← mat_exp_nat_mul]; congr 1
          exact congrArg (· • B_aux ε) (mul_div_cancel₀ s (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)).symm
        have hdiff : ‖T_osc ε h ^ (n + 1) - exp (s • B_aux ε)‖ ≤ s ^ 2 / ((n + 1 : ℕ) : ℝ) := by
          rw [hBn]
          refine (hpow_diff _ _ (n + 1) hT1 hB1).trans ?_
          refine (mul_le_mul_of_nonneg_left hTe (by positivity)).trans_eq ?_
          simp only [h]; field_simp [show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]
        have hfac : Mn n - M₀ =
            S * (H_aux * (T_osc ε h ^ (n + 1) - exp (s • B_aux ε)) * J_aux) * Sinv := by
          simp only [Mn, M₀, h, Matrix.mul_sub, Matrix.sub_mul]
        rw [hfac]
        have h1 := (Matrix.l2_opNorm_mul (S * (H_aux * _ * J_aux)) Sinv).trans
          (mul_le_mul ((Matrix.l2_opNorm_mul S _).trans (mul_le_mul hS_n
            ((Matrix.l2_opNorm_mul _ J_aux).trans (mul_le_mul
              ((Matrix.l2_opNorm_mul H_aux _).trans (mul_le_mul norm_H_aux_le hdiff
                (norm_nonneg _) (Real.sqrt_nonneg _)))
              norm_J_aux_le (norm_nonneg _) (by positivity))) (norm_nonneg _) zero_le_one))
            hSinv_n (norm_nonneg _) (by positivity))
        refine h1.trans_eq ?_
        have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        calc 1 * (Real.sqrt 3 * (s ^ 2 / ((n + 1 : ℕ) : ℝ)) * Real.sqrt 3) * (Real.sqrt ε)⁻¹
            = (Real.sqrt 3 * Real.sqrt 3) * (Real.sqrt ε)⁻¹ * s ^ 2 / ((n + 1 : ℕ) : ℝ) := by ring
          _ = 3 * (Real.sqrt ε)⁻¹ * s ^ 2 / ((n + 1 : ℕ) : ℝ) := by rw [h3]
      · exact tendsto_const_nhds (x := 3 * (Real.sqrt ε)⁻¹ * s ^ 2) |>.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    -- For any `0 < δ < r₀`, `radius_lower` gives `n` with `r₀ - δ < gelfandRadius (toCLM (Mn n))`
    have hδ_le : ∀ δ : ℝ, 0 < δ → δ < r₀ →
        ((Real.log (r₀ - δ) / (ε * s) : ℝ) : EReal) ≤ exponent K_osc ε := fun δ hδ0 hδr => by
      have hlt_rad : r₀ - δ < gelfandRadius (toCLM M₀) := by linarith
      have hev_n : ∀ᶠ n in atTop, r₀ - δ < gelfandRadius (toCLM (Mn n)) :=
        (toCLM_continuous.tendsto M₀ |>.comp hMn_lim).eventually (SwitchedDAE.radius_lower hlt_rad)
      obtain ⟨n, hn_rad⟩ := hev_n.exists
      let h_phys := ε * s / ((n + 1 : ℕ) : ℝ)
      let h := s / ((n + 1 : ℕ) : ℝ)
      have hh_pos : 0 < h_phys := div_pos (mul_pos hε0 hs) (by positivity)
      have hstep_div : h_phys / ε = h := by simp only [h_phys, h]; field_simp [hε0.ne']
      let d0 : K_osc × Set.Ioi (0 : ℝ) := (⟨mode0, Set.mem_insert _ _⟩, ⟨h_phys, hh_pos⟩)
      let d1 : K_osc × Set.Ioi (0 : ℝ) := (⟨mode1, Set.mem_insert_of_mem _ rfl⟩, ⟨h_phys, hh_pos⟩)
      let w_n : Word K_osc := List.replicate n d0 ++ [d1]
      have hdur_w : duration w_n = ε * s := by
        simp only [w_n, duration, List.map_append, List.sum_append, List.map_replicate,
          List.sum_replicate, List.map_singleton, List.sum_singleton, nsmul_eq_mul,
          d0, d1, h_phys]
        field_simp [show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]
        push_cast; ring
      have hper := periodic_word_le_exponent model_K_osc.2.1 (ε := ε) w_n (by rw [hdur_w]; exact mul_pos hε0 hs)
      -- Compare radii via `P * I_diag = I_diag * (Q_aux * T_osc ε h ^ (n+1))`
      let P_mat : Mat 56 := T_yz * product (physical ε) w_n * T_yz_inv
      have hP_I : P_mat * I_diag = I_diag * (Q_aux * T_osc ε h ^ (n + 1)) := by
        have hrep : ∀ m : ℕ,
            T_yz * ((List.replicate m d0).map fun x => R x.1.val * exp (x.2.val • physical ε x.1.val)).prod *
              (T_yz_inv * I_diag) = I_diag * T_osc ε h ^ m := fun m => by
          induction m with
          | zero =>
            simp only [List.replicate_zero, List.map_nil, List.prod_nil, Matrix.mul_one,
              pow_zero, ← Matrix.mul_assoc, T_yz_mul_inv, Matrix.one_mul]
          | succ m ihm =>
            have hc := reset_flow_conj ε hε0.ne' mode0 (Set.mem_insert _ _) h_phys
            simp only [ite_true, hstep_div] at hc
            calc _ = (T_yz * (R mode0 * exp (h_phys • physical ε mode0)) * T_yz_inv) *
                      (T_yz * ((List.replicate m d0).map fun x => R x.1.val * exp (x.2.val • physical ε x.1.val)).prod *
                        (T_yz_inv * I_diag)) := by
                    simp only [List.replicate_succ, List.map_cons, List.prod_cons, d0, Matrix.mul_assoc]
                    rw [← Matrix.mul_assoc T_yz_inv T_yz _, T_yz_inv_mul, Matrix.one_mul]
              _ = (I_diag * (1 : Mat 14) * P_z2 * Ψ_yz ε h) * (I_diag * T_osc ε h ^ m) := by rw [hc, ihm]
              _ = I_diag * T_osc ε h ^ (m + 1) := by
                    rw [Matrix.mul_one, pow_succ']; simp only [T_osc, Matrix.mul_assoc]
        have hc1 := reset_flow_conj ε hε0.ne' mode1 (Set.mem_insert_of_mem _ rfl) h_phys
        simp only [mode0_ne_mode1.symm, ite_false, hstep_div] at hc1
        calc P_mat * I_diag
            = (T_yz * (R mode1 * exp (h_phys • physical ε mode1)) * T_yz_inv) *
                (T_yz * ((List.replicate n d0).map fun x => R x.1.val * exp (x.2.val • physical ε x.1.val)).prod *
                  (T_yz_inv * I_diag)) := by
                simp only [P_mat, w_n, product, List.reverse_append, List.reverse_singleton,
                  List.reverse_replicate, List.map_append, List.map_singleton,
                  List.prod_append, List.prod_singleton, List.singleton_append,
                  List.map_cons, List.prod_cons, d1, Matrix.mul_assoc]
                rw [← Matrix.mul_assoc T_yz_inv T_yz _, T_yz_inv_mul, Matrix.one_mul]
          _ = (I_diag * Q_aux * P_z2 * Ψ_yz ε h) * (I_diag * T_osc ε h ^ n) := by rw [hc1, hrep n]
          _ = I_diag * (Q_aux * T_osc ε h ^ (n + 1)) := by
                rw [pow_succ']; simp only [T_osc, Matrix.mul_assoc]
      have hPk_I : ∀ k : ℕ, P_mat ^ k * I_diag = I_diag * (Q_aux * T_osc ε h ^ (n + 1)) ^ k := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hP_I, Matrix.mul_assoc]
      have hPk_conj : ∀ k : ℕ, P_mat ^ k = T_yz * (product (physical ε) w_n) ^ k * T_yz_inv := fun k => by
        induction k with
        | zero => simp [T_yz_mul_inv]
        | succ k ih =>
          rw [pow_succ', pow_succ', ih]
          simp only [P_mat, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc T_yz_inv T_yz _, T_yz_inv_mul, Matrix.one_mul]
      have hQ_pow : ∀ k : ℕ, 1 ≤ k →
          H_aux * (Q_aux * T_osc ε h ^ (n + 1)) ^ k * J_aux =
            (H_aux * T_osc ε h ^ (n + 1) * J_aux) ^ k := fun k hk => by
        induction k, hk using Nat.le_induction with
        | base => simp [Q_aux, ← Matrix.mul_assoc, H_aux_mul_J_aux]
        | succ k hk ih =>
          have hstep : H_aux * (Q_aux * T_osc ε h ^ (n + 1)) ^ (k + 1) * J_aux =
              (H_aux * T_osc ε h ^ (n + 1) * J_aux) *
              (H_aux * (Q_aux * T_osc ε h ^ (n + 1)) ^ k * J_aux) := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            let X := T_osc ε h ^ (n + 1)
            change H_aux * (Q_aux * X) ^ (m + 2) * J_aux =
              (H_aux * X * J_aux) * (H_aux * (Q_aux * X) ^ (m + 1) * J_aux)
            calc H_aux * (Q_aux * X) ^ (m + 2) * J_aux
                = H_aux * ((Q_aux * X) * (Q_aux * X) ^ (m + 1)) * J_aux := by
                    rw [pow_succ' (Q_aux * X) (m + 1)]
              _ = (H_aux * J_aux) * H_aux * X * ((J_aux * H_aux) * X * (Q_aux * X) ^ m) * J_aux := by
                    rw [pow_succ' (Q_aux * X) m]; simp only [Q_aux, Matrix.mul_assoc]
              _ = H_aux * X * J_aux * H_aux * X * (Q_aux * X) ^ m * J_aux := by
                    rw [H_aux_mul_J_aux, Matrix.one_mul]; simp only [Matrix.mul_assoc]
              _ = (H_aux * X * J_aux) * ((H_aux * J_aux) * H_aux * X * (Q_aux * X) ^ m * J_aux) := by
                    rw [H_aux_mul_J_aux, Matrix.one_mul]; simp only [Matrix.mul_assoc]
              _ = (H_aux * X * J_aux) * (H_aux * (Q_aux * X) ^ (m + 1) * J_aux) := by
                    rw [pow_succ' (Q_aux * X) m]; simp only [Q_aux, Matrix.mul_assoc]
          rw [hstep, ih]; exact (pow_succ' (H_aux * T_osc ε h ^ (n + 1) * J_aux) k).symm
      have hMn_pow : ∀ k : ℕ, 1 ≤ k →
          (Mn n) ^ k = S * H_aux * P_z2 * (T_yz * (product (physical ε) w_n) ^ k * T_yz_inv) *
            I_diag * J_aux * Sinv := fun k hk => by
        have hS_pow : ∀ m : ℕ, 1 ≤ m →
            (Mn n) ^ m = S * (H_aux * T_osc ε h ^ (n + 1) * J_aux) ^ m * Sinv := fun m hm => by
          induction m, hm using Nat.le_induction with
          | base => simp [Mn, h, Matrix.mul_assoc]
          | succ m hm ih =>
            rw [pow_succ', pow_succ', ih]
            simp only [Mn, h, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Sinv S _, hSinvS, Matrix.one_mul]
        rw [hS_pow k hk, ← hQ_pow k hk, ← hPk_conj k]
        calc S * (H_aux * (Q_aux * T_osc ε h ^ (n + 1)) ^ k * J_aux) * Sinv
            = S * H_aux * (P_z2 * I_diag) * (Q_aux * T_osc ε h ^ (n + 1)) ^ k * J_aux * Sinv := by
                rw [P_z2_mul_I_diag, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = S * H_aux * P_z2 * (I_diag * (Q_aux * T_osc ε h ^ (n + 1)) ^ k) * J_aux * Sinv := by
                simp only [Matrix.mul_assoc]
          _ = S * H_aux * P_z2 * (P_mat ^ k * I_diag) * J_aux * Sinv := by rw [← hPk_I k]
          _ = _ := by simp only [Matrix.mul_assoc]
      let C_cmp : ℝ := 12 * (Real.sqrt ε)⁻¹ * Real.sqrt 2 + 1
      have hrad_cmp : gelfandRadius (toCLM (Mn n)) ≤
          gelfandRadius (toCLM (product (physical ε) w_n)) := by
        refine gelfandRadius_le_of_norm_pow_le C_cmp fun k => ?_
        rw [← toCLM_pow, ← toCLM_pow, norm_toCLM, norm_toCLM]
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
        · simp [C_cmp]
        · rw [hMn_pow k hk]
          have hchain : ‖S * H_aux * P_z2 * (T_yz * (product (physical ε) w_n) ^ k * T_yz_inv) *
                I_diag * J_aux * Sinv‖ ≤
              ‖S‖ * ‖H_aux‖ * ‖P_z2‖ * (‖T_yz‖ * ‖(product (physical ε) w_n) ^ k‖ * ‖T_yz_inv‖) *
                ‖I_diag‖ * ‖J_aux‖ * ‖Sinv‖ := by
            have m1 := Matrix.l2_opNorm_mul (S * H_aux * P_z2 * (T_yz * (product (physical ε) w_n) ^ k * T_yz_inv) * I_diag * J_aux) Sinv
            have m2 := Matrix.l2_opNorm_mul (S * H_aux * P_z2 * (T_yz * (product (physical ε) w_n) ^ k * T_yz_inv) * I_diag) J_aux
            have m3 := Matrix.l2_opNorm_mul (S * H_aux * P_z2 * (T_yz * (product (physical ε) w_n) ^ k * T_yz_inv)) I_diag
            have m4 := Matrix.l2_opNorm_mul (S * H_aux * P_z2) (T_yz * (product (physical ε) w_n) ^ k * T_yz_inv)
            have m5 := Matrix.l2_opNorm_mul (T_yz * (product (physical ε) w_n) ^ k) T_yz_inv
            have m6 := Matrix.l2_opNorm_mul T_yz ((product (physical ε) w_n) ^ k)
            have m7 := Matrix.l2_opNorm_mul (S * H_aux) P_z2
            have m8 := Matrix.l2_opNorm_mul S H_aux
            calc _ ≤ _ * ‖Sinv‖ := m1
              _ ≤ (_ * ‖J_aux‖) * ‖Sinv‖ := mul_le_mul_of_nonneg_right m2 (norm_nonneg _)
              _ ≤ ((_ * ‖I_diag‖) * ‖J_aux‖) * ‖Sinv‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m3 (norm_nonneg _)) (norm_nonneg _)
              _ ≤ (((‖S * H_aux * P_z2‖ * ‖T_yz * (product (physical ε) w_n) ^ k * T_yz_inv‖) * ‖I_diag‖) * ‖J_aux‖) * ‖Sinv‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m4 (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
              _ ≤ (((((‖S‖ * ‖H_aux‖) * ‖P_z2‖) * ((‖T_yz‖ * ‖(product (physical ε) w_n) ^ k‖) * ‖T_yz_inv‖)) * ‖I_diag‖) * ‖J_aux‖) * ‖Sinv‖ := by
                  have hSHP : ‖S * H_aux * P_z2‖ ≤ (‖S‖ * ‖H_aux‖) * ‖P_z2‖ :=
                    m7.trans (mul_le_mul_of_nonneg_right m8 (norm_nonneg _))
                  have hTYZ : ‖T_yz * (product (physical ε) w_n) ^ k * T_yz_inv‖ ≤
                      (‖T_yz‖ * ‖(product (physical ε) w_n) ^ k‖) * ‖T_yz_inv‖ :=
                    m5.trans (mul_le_mul_of_nonneg_right m6 (norm_nonneg _))
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (mul_le_mul hSHP hTYZ (norm_nonneg _) (by positivity))
                      (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
          refine hchain.trans ?_
          have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
          have hbd : ‖S‖ * ‖H_aux‖ * ‖P_z2‖ * (‖T_yz‖ * ‖(product (physical ε) w_n) ^ k‖ * ‖T_yz_inv‖) *
                ‖I_diag‖ * ‖J_aux‖ * ‖Sinv‖ ≤
              1 * Real.sqrt 3 * 1 * (2 * ‖(product (physical ε) w_n) ^ k‖ * 2) *
                Real.sqrt 2 * Real.sqrt 3 * (Real.sqrt ε)⁻¹ := by
            have p1 : ‖S‖ * ‖H_aux‖ ≤ 1 * Real.sqrt 3 :=
              mul_le_mul hS_n norm_H_aux_le (norm_nonneg _) zero_le_one
            have p2 : ‖S‖ * ‖H_aux‖ * ‖P_z2‖ ≤ 1 * Real.sqrt 3 * 1 :=
              mul_le_mul p1 norm_P_z2_le (norm_nonneg _) (by positivity)
            have p3 : ‖T_yz‖ * ‖(product (physical ε) w_n) ^ k‖ * ‖T_yz_inv‖ ≤
                2 * ‖(product (physical ε) w_n) ^ k‖ * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right norm_T_yz_le (norm_nonneg _))
                norm_T_yz_inv_le (norm_nonneg _) (by positivity)
            have p4 : ‖S‖ * ‖H_aux‖ * ‖P_z2‖ * (‖T_yz‖ * ‖(product (physical ε) w_n) ^ k‖ * ‖T_yz_inv‖) ≤
                1 * Real.sqrt 3 * 1 * (2 * ‖(product (physical ε) w_n) ^ k‖ * 2) :=
              mul_le_mul p2 p3 (by positivity) (by positivity)
            have p5 : ‖S‖ * ‖H_aux‖ * ‖P_z2‖ * (‖T_yz‖ * ‖(product (physical ε) w_n) ^ k‖ * ‖T_yz_inv‖) * ‖I_diag‖ ≤
                1 * Real.sqrt 3 * 1 * (2 * ‖(product (physical ε) w_n) ^ k‖ * 2) * Real.sqrt 2 :=
              mul_le_mul p4 norm_I_diag_le (norm_nonneg _) (by positivity)
            have p6 : ‖S‖ * ‖H_aux‖ * ‖P_z2‖ * (‖T_yz‖ * ‖(product (physical ε) w_n) ^ k‖ * ‖T_yz_inv‖) * ‖I_diag‖ * ‖J_aux‖ ≤
                1 * Real.sqrt 3 * 1 * (2 * ‖(product (physical ε) w_n) ^ k‖ * 2) * Real.sqrt 2 * Real.sqrt 3 :=
              mul_le_mul p5 norm_J_aux_le (norm_nonneg _) (by positivity)
            exact mul_le_mul p6 hSinv_n (norm_nonneg _) (by positivity)
          refine hbd.trans ?_
          have heq : 1 * Real.sqrt 3 * 1 * (2 * ‖(product (physical ε) w_n) ^ k‖ * 2) *
                Real.sqrt 2 * Real.sqrt 3 * (Real.sqrt ε)⁻¹ =
              12 * (Real.sqrt ε)⁻¹ * Real.sqrt 2 * ‖(product (physical ε) w_n) ^ k‖ := by
            have := h3; ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right (by linarith : 12 * (Real.sqrt ε)⁻¹ * Real.sqrt 2 ≤ C_cmp)
            (norm_nonneg _)
      have hlog_eq : ((Real.log (r₀ - δ) / (ε * s) : ℝ) : EReal) ≤
          (ENNReal.ofReal (gelfandRadius (toCLM (product (physical ε) w_n)))).log /
            (duration w_n : EReal) := by
        rw [hdur_w]
        refine (SwitchedDAE.le_log_rate (mul_pos hε0 hs)).mpr ?_
        have he : Real.exp (Real.log (r₀ - δ) / (ε * s) * (ε * s)) = r₀ - δ := by
          rw [div_mul_cancel₀ _ (mul_pos hε0 hs).ne', Real.exp_log (by linarith)]
        rw [he]
        exact ENNReal.ofReal_le_ofReal (hn_rad.le.trans hrad_cmp)
      exact hlog_eq.trans hper
    -- Let `δ → 0⁺`: `log r₀ / (ε * s) = q_aux_fun ε s - 1 / 8 ≤ exponent K_osc ε`
    have hq_eq : Real.log r₀ / (ε * s) = q_aux_fun ε s - 1 / 8 := by
      unfold q_aux_fun
      have hpos1 : 0 < Real.exp (-ε * s / 8) := Real.exp_pos _
      have hpos2 : 0 < a + |b| := by linarith [abs_nonneg b]
      rw [show r₀ = Real.exp (-ε * s / 8) * (a + |b|) from rfl,
          Real.log_mul hpos1.ne' hpos2.ne', Real.log_exp]
      have hab : a + |b| = 1 - s * Real.exp (-2 * s) +
          Real.sqrt ε * s * Real.exp (-s) * |Real.cos (s / 8)| := by
        simp [a, b, abs_mul, abs_of_pos hsq, abs_of_pos hs, abs_of_pos (Real.exp_pos _)]
      rw [hab]; field_simp [hε0.ne', hs.ne']; ring
    rw [← hq_eq]
    by_cases htop : exponent K_osc ε = ⊤
    · rw [htop]; exact le_top
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    cases c with
    | bot => exact bot_le
    | top => exact absurd hc not_top_lt
    | coe y =>
      have hy : y < Real.log r₀ / (ε * s) := by exact_mod_cast hc
      have hlim : Tendsto (fun δ : ℝ => Real.log (r₀ - δ) / (ε * s)) (𝓝[>] 0) (𝓝 (Real.log r₀ / (ε * s))) := by
        have hc1 : ContinuousAt (fun δ : ℝ => Real.log (r₀ - δ) / (ε * s)) 0 := by
          have : r₀ - 0 ≠ 0 := by linarith
          exact (((Real.continuousAt_log this).comp (continuousAt_const.sub continuousAt_id)).div_const _)
        simpa using hc1.tendsto.mono_left nhdsWithin_le_nhds
      have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), y < Real.log (r₀ - δ) / (ε * s) :=
        hlim.eventually (lt_mem_nhds hy)
      have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo (0 : ℝ) r₀ := Ioo_mem_nhdsGT hr₀_pos
      obtain ⟨δ, hδy, hδi⟩ := (h1.and h2).exists
      exact (EReal.coe_le_coe_iff.mpr hδy.le).trans (hδ_le δ hδi.1 hδi.2)
  -- Take `sSup` over all `s > 0`
  have hnot_top : exponent K_osc ε ≠ ⊤ := by
    intro h; have hle := exponent_K_osc_le hε0 hε1; rw [h] at hle; simp at hle
  have hnot_bot : exponent K_osc ε ≠ ⊥ := by
    intro h; have h1 := hs_le 1 zero_lt_one; rw [h] at h1; exact EReal.coe_ne_bot _ (le_bot_iff.mp h1)
  let l : ℝ := (exponent K_osc ε).toReal
  have hl_eq : exponent K_osc ε = (l : EReal) := (EReal.coe_toReal hnot_top hnot_bot).symm
  rw [hl_eq, EReal.coe_le_coe_iff]
  unfold q_aux
  have hne : (q_aux_fun ε '' Set.Ioi 0).Nonempty := ⟨q_aux_fun ε 1, 1, zero_lt_one, rfl⟩
  have hsup_le : sSup (q_aux_fun ε '' Set.Ioi 0) ≤ l + 1 / 8 := by
    refine csSup_le hne ?_
    rintro _ ⟨s, hs, rfl⟩
    have h1 := hs_le s hs
    rw [hl_eq, EReal.coe_le_coe_iff] at h1
    linarith
  linarith

/-- Proposition 3.3 (`oscillations.tex`): `exponent K_osc ε = q_aux ε` for `0 < ε ≤ 1/256`. -/
theorem exponent_K_osc_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 256) :
    exponent K_osc ε = (q_aux ε : EReal) :=
  le_antisymm (exponent_K_osc_le hε0 hε1) (q_aux_le_exponent_K_osc hε0 hε1)

/-- Full proof of Theorem 1.1 (`statement_1_1`). -/
theorem proof_1_1 : statement_1_1 := by
  have hrat1 : RationalEntries (1 : Mat 14) := fun i j => by
    by_cases h : i = j
    · subst h; exact ⟨1, by simp [Matrix.one_apply]⟩
    · exact ⟨0, by simp [Matrix.one_apply, h]⟩
  have h0 := model_props_mode 1 hrat1 (mul_one 1)
  have h1 := model_props_mode Q_aux rationalEntries_Q_aux Q_aux_idem
  have hpe : ProfileEstimate K_osc := by
    refine ⟨2, 1 / 256, by norm_num, by norm_num, by norm_num, fun ε hε0 hε_lt => ?_⟩
    refine ⟨q_aux ε, exponent_K_osc_eq hε0 hε_lt.le, ?_⟩
    have := q_aux_approx_profile hε0 (by linarith)
    rwa [show -(1 / 8 : ℝ) = -1 / 8 by ring] at this
  refine ⟨mode0, mode1, mode0_ne_mode1, rfl, model_K_osc, ?_, finite_resets_K_osc,
    bar_tilde_K_osc.1, bar_tilde_K_osc.2, profile_isGreatest, hpe, ?_⟩
  · intro k hk
    rcases hk with rfl | rfl
    · exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1⟩
    · exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1⟩
  · obtain ⟨m, hm_least, hm_lt, hm_range⟩ := profile_exists_min
    exact ⟨m, hm_least, hm_lt, clusters_eq_of_profileEstimate hpe hm_least hm_range⟩

end ImpulsiveProof


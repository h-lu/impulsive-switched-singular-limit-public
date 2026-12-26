module
public import Impulsive.MatrixExp

/-!
# Single-dwell singular perturbation estimates (Lemma 2.2)

Stratifies `K : Set (Mode d)` by the discrete slow dimension `ℓ : Fin (d + 1)`, proves
compactness/continuity on each stratum, finiteness and attainment of `slowMax K`, the block
coordinate change `T_i`, uniform exponential decay of `exp (s • F i) - proj i`, and the
perturbed single-dwell estimates of Lemma 2.2 (`single_dwell_exp_bound`,
`single_dwell_slow_limit`, `single_dwell_sqrt_limit`), plus `slowMax_le_bar` and
`slowMax_le_lowerLimit`.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace MeasureTheory intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace ImpulsiveProof

/-! ### Block assembly and L2 operator norm helpers -/

/-- Equivalence splitting `Fin d` into the first `ℓ` coordinates and the remaining `d - ℓ`. -/
def splitEquiv {d : ℕ} (ℓ : Fin (d + 1)) : Fin ℓ.val ⊕ Fin (d - ℓ.val) ≃ Fin d :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Row-selector matrix for the first `ℓ` coordinates (fixed-dimension version of `slowRows`). -/
def slowRowsF {d : ℕ} (ℓ : Fin (d + 1)) : Rect ℓ.val d :=
  (1 : Mat d).submatrix (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt)) id

/-- Row-selector matrix for the last `d - ℓ` coordinates (fixed-dimension version of `fastRows`). -/
def fastRowsF {d : ℕ} (ℓ : Fin (d + 1)) : Rect (d - ℓ.val) d :=
  (1 : Mat d).submatrix (fun j : Fin (d - ℓ.val) => ⟨ℓ.val + j.val, by omega⟩) id

lemma slowRowsF_apply {d : ℕ} (ℓ : Fin (d + 1)) (a : Fin ℓ.val) (b : Fin d) :
    slowRowsF ℓ a b = if a.val = b.val then 1 else 0 := by
  simp [slowRowsF, Matrix.one_apply, Fin.ext_iff]

lemma fastRowsF_apply {d : ℕ} (ℓ : Fin (d + 1)) (a : Fin (d - ℓ.val)) (b : Fin d) :
    fastRowsF ℓ a b = if ℓ.val + a.val = b.val then 1 else 0 := by
  simp [fastRowsF, Matrix.one_apply, Fin.ext_iff]

lemma slowRows_eq_F {d : ℕ} (i : Mode d) : slowRows i = slowRowsF i.1 := rfl
lemma fastRows_eq_F {d : ℕ} (i : Mode d) : fastRows i = fastRowsF i.1 := rfl

lemma slowRowsF_mul_transpose {d : ℕ} (ℓ : Fin (d + 1)) :
    slowRowsF ℓ * (slowRowsF ℓ).transpose = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, slowRowsF_apply, Matrix.one_apply]
  have : ∀ k : Fin d, (if a.val = k.val then (1 : ℝ) else 0) *
      (if b.val = k.val then (1 : ℝ) else 0) =
      if k = ⟨a.val, by omega⟩ then (if a = b then 1 else 0) else 0 := by
    intro k
    by_cases hk : k = ⟨a.val, by omega⟩
    · subst hk; simp [Fin.ext_iff]; by_cases h : a.val = b.val <;> simp [h, eq_comm]
    · have : a.val ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [hk, this]
  simp [this]

lemma fastRowsF_mul_transpose {d : ℕ} (ℓ : Fin (d + 1)) :
    fastRowsF ℓ * (fastRowsF ℓ).transpose = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, fastRowsF_apply, Matrix.one_apply]
  have : ∀ k : Fin d, (if ℓ.val + a.val = k.val then (1 : ℝ) else 0) *
      (if ℓ.val + b.val = k.val then (1 : ℝ) else 0) =
      if k = ⟨ℓ.val + a.val, by omega⟩ then (if a = b then 1 else 0) else 0 := by
    intro k
    by_cases hk : k = ⟨ℓ.val + a.val, by omega⟩
    · subst hk; simp [Fin.ext_iff]; by_cases h : a.val = b.val <;> simp [h, eq_comm]
    · have : ℓ.val + a.val ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [hk, this]
  simp [this]

lemma slowRowsF_mul_fastRowsF_transpose {d : ℕ} (ℓ : Fin (d + 1)) :
    slowRowsF ℓ * (fastRowsF ℓ).transpose = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, slowRowsF_apply, fastRowsF_apply,
    Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : a.val = k.val
  · have : ℓ.val + b.val ≠ k.val := by omega
    simp [h, this]
  · simp [h]

lemma fastRowsF_mul_slowRowsF_transpose {d : ℕ} (ℓ : Fin (d + 1)) :
    fastRowsF ℓ * (slowRowsF ℓ).transpose = 0 := by
  have := congrArg Matrix.transpose (slowRowsF_mul_fastRowsF_transpose ℓ)
  simpa [Matrix.transpose_mul] using this

lemma slow_add_fast_proj {d : ℕ} (ℓ : Fin (d + 1)) :
    (slowRowsF ℓ).transpose * slowRowsF ℓ + (fastRowsF ℓ).transpose * fastRowsF ℓ = 1 := by
  ext a b
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, slowRowsF_apply,
    fastRowsF_apply, Matrix.one_apply]
  by_cases ha : a.val < ℓ.val
  · have h2 : ∑ x : Fin (d - ℓ.val), (if ℓ.val + x.val = a.val then (1 : ℝ) else 0) *
        (if ℓ.val + x.val = b.val then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [show ℓ.val + x.val ≠ a.val by omega]
    rw [h2, add_zero]
    have h1 : ∀ x : Fin ℓ.val, (if x.val = a.val then (1 : ℝ) else 0) *
        (if x.val = b.val then (1 : ℝ) else 0) =
        if x = ⟨a.val, ha⟩ then (if a = b then 1 else 0) else 0 := by
      intro x
      by_cases hx : x = ⟨a.val, ha⟩
      · subst hx; simp [Fin.ext_iff]
      · have : x.val ≠ a.val := fun h => hx (Fin.ext h)
        simp [hx, this]
    simp [h1]
  · have h1 : ∑ x : Fin ℓ.val, (if x.val = a.val then (1 : ℝ) else 0) *
        (if x.val = b.val then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [show x.val ≠ a.val by omega]
    rw [h1, zero_add]
    have h2 : ∀ x : Fin (d - ℓ.val), (if ℓ.val + x.val = a.val then (1 : ℝ) else 0) *
        (if ℓ.val + x.val = b.val then (1 : ℝ) else 0) =
        if x = ⟨a.val - ℓ.val, by omega⟩ then (if a = b then 1 else 0) else 0 := by
      intro x
      by_cases hx : x = ⟨a.val - ℓ.val, by omega⟩
      · subst hx; simp [Fin.ext_iff, show ℓ.val + (a.val - ℓ.val) = a.val by omega]
      · have : ℓ.val + x.val ≠ a.val := fun h => hx (Fin.ext (by
          have : a.val - ℓ.val = x.val := by omega
          exact this.symm))
        simp [hx, this]
    simp [h2]

/-- Assemble four blocks into a `d × d` matrix via `slowRowsF` and `fastRowsF`. -/
def blockMat {d : ℕ} (ℓ : Fin (d + 1)) (X₁₁ : Mat ℓ.val) (X₁₂ : Rect ℓ.val (d - ℓ.val))
    (X₂₁ : Rect (d - ℓ.val) ℓ.val) (X₂₂ : Mat (d - ℓ.val)) : Mat d :=
  (slowRowsF ℓ).transpose * X₁₁ * slowRowsF ℓ +
  (slowRowsF ℓ).transpose * X₁₂ * fastRowsF ℓ +
  (fastRowsF ℓ).transpose * X₂₁ * slowRowsF ℓ +
  (fastRowsF ℓ).transpose * X₂₂ * fastRowsF ℓ

lemma norm_slowRowsF_le {d : ℕ} (ℓ : Fin (d + 1)) : ‖slowRowsF ℓ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (slowRowsF ℓ)).toContinuousLinearMap x‖ ^ 2 ≤
      ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hval : ∀ a : Fin ℓ.val,
        ((slowRowsF ℓ *ᵥ WithLp.ofLp x) a) = WithLp.ofLp x ⟨a.val, by omega⟩ := by
      intro a
      simp only [Matrix.mulVec, dotProduct, slowRowsF_apply]
      simp [show ∀ b : Fin d, (if a.val = b.val then (1 : ℝ) else 0) * WithLp.ofLp x b =
          if b = ⟨a.val, by omega⟩ then WithLp.ofLp x ⟨a.val, by omega⟩ else 0 from fun b => by
        by_cases h : b = ⟨a.val, by omega⟩
        · subst h; simp
        · simp [h, show a.val ≠ b.val from fun he => h (Fin.ext he.symm)]]
    calc ∑ a : Fin ℓ.val, ((slowRowsF ℓ *ᵥ WithLp.ofLp x) a) ^ 2
        = ∑ a : Fin ℓ.val, (WithLp.ofLp x ⟨a.val, by omega⟩) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => by rw [hval a]
      _ ≤ ∑ b : Fin d, (WithLp.ofLp x b) ^ 2 := by
          let emb : Fin ℓ.val ↪ Fin d := ⟨fun a => ⟨a.val, by omega⟩, fun a b h => Fin.ext (by simpa using h)⟩
          calc ∑ a : Fin ℓ.val, (WithLp.ofLp x (emb a)) ^ 2
              = ∑ b ∈ Finset.univ.map emb, (WithLp.ofLp x b) ^ 2 :=
                (Finset.sum_map Finset.univ emb (fun b => (WithLp.ofLp x b) ^ 2)).symm
            _ ≤ ∑ b : Fin d, (WithLp.ofLp x b) ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  exact le_of_sq_le_sq hsq (norm_nonneg x)

lemma norm_fastRowsF_le {d : ℕ} (ℓ : Fin (d + 1)) : ‖fastRowsF ℓ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (fastRowsF ℓ)).toContinuousLinearMap x‖ ^ 2 ≤
      ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hval : ∀ a : Fin (d - ℓ.val),
        ((fastRowsF ℓ *ᵥ WithLp.ofLp x) a) = WithLp.ofLp x ⟨ℓ.val + a.val, by omega⟩ := by
      intro a
      simp only [Matrix.mulVec, dotProduct, fastRowsF_apply]
      simp [show ∀ b : Fin d, (if ℓ.val + a.val = b.val then (1 : ℝ) else 0) * WithLp.ofLp x b =
          if b = ⟨ℓ.val + a.val, by omega⟩ then WithLp.ofLp x ⟨ℓ.val + a.val, by omega⟩ else 0
        from fun b => by
          by_cases h : b = ⟨ℓ.val + a.val, by omega⟩
          · subst h; simp
          · simp [h, show ℓ.val + a.val ≠ b.val from fun he => h (Fin.ext he.symm)]]
    calc ∑ a : Fin (d - ℓ.val), ((fastRowsF ℓ *ᵥ WithLp.ofLp x) a) ^ 2
        = ∑ a : Fin (d - ℓ.val), (WithLp.ofLp x ⟨ℓ.val + a.val, by omega⟩) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => by rw [hval a]
      _ ≤ ∑ b : Fin d, (WithLp.ofLp x b) ^ 2 := by
          let emb : Fin (d - ℓ.val) ↪ Fin d :=
            ⟨fun a => ⟨ℓ.val + a.val, by omega⟩, fun a b h => Fin.ext (by
              have := congrArg Fin.val h; dsimp at this; omega)⟩
          calc ∑ a : Fin (d - ℓ.val), (WithLp.ofLp x (emb a)) ^ 2
              = ∑ b ∈ Finset.univ.map emb, (WithLp.ofLp x b) ^ 2 :=
                (Finset.sum_map Finset.univ emb (fun b => (WithLp.ofLp x b) ^ 2)).symm
            _ ≤ ∑ b : Fin d, (WithLp.ofLp x b) ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  exact le_of_sq_le_sq hsq (norm_nonneg x)

lemma norm_slowRowsF_transpose_le {d : ℕ} (ℓ : Fin (d + 1)) : ‖(slowRowsF ℓ).transpose‖ ≤ 1 := by
  have := Matrix.l2_opNorm_conjTranspose (slowRowsF ℓ)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [this]; exact norm_slowRowsF_le ℓ

lemma norm_fastRowsF_transpose_le {d : ℕ} (ℓ : Fin (d + 1)) : ‖(fastRowsF ℓ).transpose‖ ≤ 1 := by
  have := Matrix.l2_opNorm_conjTranspose (fastRowsF ℓ)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [this]; exact norm_fastRowsF_le ℓ

lemma blockMat_norm_le {d : ℕ} (ℓ : Fin (d + 1))
    (X₁₁ : Mat ℓ.val) (X₁₂ : Rect ℓ.val (d - ℓ.val))
    (X₂₁ : Rect (d - ℓ.val) ℓ.val) (X₂₂ : Mat (d - ℓ.val)) :
    ‖blockMat ℓ X₁₁ X₁₂ X₂₁ X₂₂‖ ≤ ‖X₁₁‖ + ‖X₁₂‖ + ‖X₂₁‖ + ‖X₂₂‖ := by
  have h1 : ‖(slowRowsF ℓ).transpose * X₁₁ * slowRowsF ℓ‖ ≤ ‖X₁₁‖ := by
    calc _ ≤ ‖(slowRowsF ℓ).transpose‖ * ‖X₁₁‖ * ‖slowRowsF ℓ‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * ‖X₁₁‖ * 1 := by
          gcongr
          · exact norm_slowRowsF_transpose_le ℓ
          · exact norm_slowRowsF_le ℓ
      _ = ‖X₁₁‖ := by ring
  have h2 : ‖(slowRowsF ℓ).transpose * X₁₂ * fastRowsF ℓ‖ ≤ ‖X₁₂‖ := by
    calc _ ≤ ‖(slowRowsF ℓ).transpose‖ * ‖X₁₂‖ * ‖fastRowsF ℓ‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * ‖X₁₂‖ * 1 := by
          gcongr
          · exact norm_slowRowsF_transpose_le ℓ
          · exact norm_fastRowsF_le ℓ
      _ = ‖X₁₂‖ := by ring
  have h3 : ‖(fastRowsF ℓ).transpose * X₂₁ * slowRowsF ℓ‖ ≤ ‖X₂₁‖ := by
    calc _ ≤ ‖(fastRowsF ℓ).transpose‖ * ‖X₂₁‖ * ‖slowRowsF ℓ‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * ‖X₂₁‖ * 1 := by
          gcongr
          · exact norm_fastRowsF_transpose_le ℓ
          · exact norm_slowRowsF_le ℓ
      _ = ‖X₂₁‖ := by ring
  have h4 : ‖(fastRowsF ℓ).transpose * X₂₂ * fastRowsF ℓ‖ ≤ ‖X₂₂‖ := by
    calc _ ≤ ‖(fastRowsF ℓ).transpose‖ * ‖X₂₂‖ * ‖fastRowsF ℓ‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * ‖X₂₂‖ * 1 := by
          gcongr
          · exact norm_fastRowsF_transpose_le ℓ
          · exact norm_fastRowsF_le ℓ
      _ = ‖X₂₂‖ := by ring
  unfold blockMat
  have ha1 := norm_add_le
    ((slowRowsF ℓ).transpose * X₁₁ * slowRowsF ℓ +
      (slowRowsF ℓ).transpose * X₁₂ * fastRowsF ℓ +
      (fastRowsF ℓ).transpose * X₂₁ * slowRowsF ℓ)
    ((fastRowsF ℓ).transpose * X₂₂ * fastRowsF ℓ)
  have ha2 := norm_add_le
    ((slowRowsF ℓ).transpose * X₁₁ * slowRowsF ℓ +
      (slowRowsF ℓ).transpose * X₁₂ * fastRowsF ℓ)
    ((fastRowsF ℓ).transpose * X₂₁ * slowRowsF ℓ)
  have ha3 := norm_add_le
    ((slowRowsF ℓ).transpose * X₁₁ * slowRowsF ℓ)
    ((slowRowsF ℓ).transpose * X₁₂ * fastRowsF ℓ)
  linarith

lemma blockMat_mul {d : ℕ} (ℓ : Fin (d + 1))
    (A₁₁ : Mat ℓ.val) (A₁₂ : Rect ℓ.val (d - ℓ.val))
    (A₂₁ : Rect (d - ℓ.val) ℓ.val) (A₂₂ : Mat (d - ℓ.val))
    (B₁₁ : Mat ℓ.val) (B₁₂ : Rect ℓ.val (d - ℓ.val))
    (B₂₁ : Rect (d - ℓ.val) ℓ.val) (B₂₂ : Mat (d - ℓ.val)) :
    blockMat ℓ A₁₁ A₁₂ A₂₁ A₂₂ * blockMat ℓ B₁₁ B₁₂ B₂₁ B₂₂ =
      blockMat ℓ (A₁₁ * B₁₁ + A₁₂ * B₂₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂)
                 (A₂₁ * B₁₁ + A₂₂ * B₂₁) (A₂₁ * B₁₂ + A₂₂ * B₂₂) := by
  have hss := slowRowsF_mul_transpose ℓ
  have hff := fastRowsF_mul_transpose ℓ
  have hsf := slowRowsF_mul_fastRowsF_transpose ℓ
  have hfs := fastRowsF_mul_slowRowsF_transpose ℓ
  have hmul : ∀ {p q r s : ℕ} (X : Rect d r) (M : Rect r p) (U : Rect p d)
      (V : Rect d q) (N : Rect q s) (Y : Rect s d),
      (X * M * U) * (V * N * Y) = X * (M * (U * V) * N) * Y := by
    intro p q r s X M U V N Y; simp only [Matrix.mul_assoc]
  unfold blockMat
  simp only [Matrix.add_mul, Matrix.mul_add, hmul, hss, hff, hsf, hfs,
    Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  abel

lemma blockMat_one {d : ℕ} (ℓ : Fin (d + 1)) :
    blockMat ℓ 1 0 0 1 = (1 : Mat d) := by
  simp [blockMat, slow_add_fast_proj]

lemma blockMat_zero {d : ℕ} (ℓ : Fin (d + 1)) :
    blockMat ℓ 0 0 0 0 = (0 : Mat d) := by
  simp [blockMat]

lemma blockMat_add {d : ℕ} (ℓ : Fin (d + 1))
    (A₁₁ B₁₁ : Mat ℓ.val) (A₁₂ B₁₂ : Rect ℓ.val (d - ℓ.val))
    (A₂₁ B₂₁ : Rect (d - ℓ.val) ℓ.val) (A₂₂ B₂₂ : Mat (d - ℓ.val)) :
    blockMat ℓ A₁₁ A₁₂ A₂₁ A₂₂ + blockMat ℓ B₁₁ B₁₂ B₂₁ B₂₂ =
      blockMat ℓ (A₁₁ + B₁₁) (A₁₂ + B₁₂) (A₂₁ + B₂₁) (A₂₂ + B₂₂) := by
  simp only [blockMat, Matrix.mul_add, Matrix.add_mul]; abel

lemma blockMat_smul {d : ℕ} (ℓ : Fin (d + 1)) (c : ℝ)
    (A₁₁ : Mat ℓ.val) (A₁₂ : Rect ℓ.val (d - ℓ.val))
    (A₂₁ : Rect (d - ℓ.val) ℓ.val) (A₂₂ : Mat (d - ℓ.val)) :
    c • blockMat ℓ A₁₁ A₁₂ A₂₁ A₂₂ =
      blockMat ℓ (c • A₁₁) (c • A₁₂) (c • A₂₁) (c • A₂₂) := by
  simp only [blockMat, smul_add, Matrix.mul_smul, Matrix.smul_mul]

lemma blockMat_pow_diag {d : ℕ} (ℓ : Fin (d + 1))
    (A₁₁ : Mat ℓ.val) (A₂₂ : Mat (d - ℓ.val)) (k : ℕ) :
    (blockMat ℓ A₁₁ 0 0 A₂₂) ^ k = blockMat ℓ (A₁₁ ^ k) 0 0 (A₂₂ ^ k) := by
  induction k with
  | zero => simp [blockMat_one]
  | succ k ih =>
    rw [pow_succ, ih, blockMat_mul]
    simp [pow_succ]

lemma blockMat_exp_diag {d : ℕ} (ℓ : Fin (d + 1))
    (A₁₁ : Mat ℓ.val) (A₂₂ : Mat (d - ℓ.val)) :
    exp (blockMat ℓ A₁₁ 0 0 A₂₂) = blockMat ℓ (exp A₁₁) 0 0 (exp A₂₂) := by
  let _ : NormedAlgebra ℚ (Mat d) := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
  let _ : NormedAlgebra ℚ (Mat ℓ.val) := NormedAlgebra.restrictScalars ℚ ℝ (Mat ℓ.val)
  let _ : NormedAlgebra ℚ (Mat (d - ℓ.val)) := NormedAlgebra.restrictScalars ℚ ℝ (Mat (d - ℓ.val))
  let f : Mat ℓ.val × Mat (d - ℓ.val) →L[ℝ] Mat d :=
    ({ toFun := fun p => blockMat ℓ p.1 0 0 p.2
       map_add' := fun p q => by rw [blockMat_add]; simp
       map_smul' := fun c p => by simp [blockMat_smul] } :
      (Mat ℓ.val × Mat (d - ℓ.val)) →ₗ[ℝ] Mat d).toContinuousLinearMap
  have h1 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (blockMat ℓ A₁₁ 0 0 A₂₂) ^ k)
      (exp (blockMat ℓ A₁₁ 0 0 A₂₂)) :=
    exp_series_hasSum_exp' (𝕂 := ℝ) (blockMat ℓ A₁₁ 0 0 A₂₂)
  have h2 := ((exp_series_hasSum_exp' (𝕂 := ℝ) A₁₁).prodMk
    (exp_series_hasSum_exp' (𝕂 := ℝ) A₂₂)).map f.toLinearMap.toAddMonoidHom f.continuous
  refine h1.unique (h2.congr_fun fun k => ?_)
  change (k.factorial : ℝ)⁻¹ • (blockMat ℓ A₁₁ 0 0 A₂₂) ^ k =
    blockMat ℓ ((k.factorial : ℝ)⁻¹ • A₁₁ ^ k) 0 0 ((k.factorial : ℝ)⁻¹ • A₂₂ ^ k)
  simp only [blockMat_pow_diag, blockMat_smul, smul_zero]

lemma slowRowsF_mul_blockMat {d : ℕ} (ℓ : Fin (d + 1))
    (X₁₁ : Mat ℓ.val) (X₁₂ : Rect ℓ.val (d - ℓ.val))
    (X₂₁ : Rect (d - ℓ.val) ℓ.val) (X₂₂ : Mat (d - ℓ.val)) :
    slowRowsF ℓ * blockMat ℓ X₁₁ X₁₂ X₂₁ X₂₂ = X₁₁ * slowRowsF ℓ + X₁₂ * fastRowsF ℓ := by
  unfold blockMat
  simp only [Matrix.mul_add, ← Matrix.mul_assoc,
    slowRowsF_mul_transpose, slowRowsF_mul_fastRowsF_transpose,
    Matrix.one_mul, Matrix.zero_mul, add_zero]

lemma fastRowsF_mul_blockMat {d : ℕ} (ℓ : Fin (d + 1))
    (X₁₁ : Mat ℓ.val) (X₁₂ : Rect ℓ.val (d - ℓ.val))
    (X₂₁ : Rect (d - ℓ.val) ℓ.val) (X₂₂ : Mat (d - ℓ.val)) :
    fastRowsF ℓ * blockMat ℓ X₁₁ X₁₂ X₂₁ X₂₂ = X₂₁ * slowRowsF ℓ + X₂₂ * fastRowsF ℓ := by
  unfold blockMat
  simp only [Matrix.mul_add, ← Matrix.mul_assoc,
    fastRowsF_mul_transpose, fastRowsF_mul_slowRowsF_transpose,
    Matrix.one_mul, Matrix.zero_mul, zero_add]

lemma blockMat_eq_decomp {d : ℕ} (ℓ : Fin (d + 1)) (X : Mat d) :
    X = blockMat ℓ
      (slowRowsF ℓ * X * (slowRowsF ℓ).transpose)
      (slowRowsF ℓ * X * (fastRowsF ℓ).transpose)
      (fastRowsF ℓ * X * (slowRowsF ℓ).transpose)
      (fastRowsF ℓ * X * (fastRowsF ℓ).transpose) := by
  have h := slow_add_fast_proj ℓ
  calc X = 1 * X * 1 := by simp
    _ = ((slowRowsF ℓ).transpose * slowRowsF ℓ + (fastRowsF ℓ).transpose * fastRowsF ℓ) * X *
        ((slowRowsF ℓ).transpose * slowRowsF ℓ + (fastRowsF ℓ).transpose * fastRowsF ℓ) := by
          rw [h]
    _ = _ := by
          simp only [blockMat, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel

/-! ### Stratification of `Mode d` and block coordinate change `T_i` -/

section Stratify
variable {d : ℕ}

/-- Fixed-dimension stratum of `K` with slow dimension `ℓ`. -/
def stratum (K : Set (Mode d)) (ℓ : Fin (d + 1)) : Set (Mode d) :=
  {i ∈ K | i.1 = ℓ}

lemma isCompact_stratum {K : Set (Mode d)} (hK : IsCompact K) (ℓ : Fin (d + 1)) :
    IsCompact (stratum K ℓ) :=
  hK.inter_right (isClosed_eq continuous_fst continuous_const)

def AF (ℓ : Fin (d + 1)) (i : Mode d) : Mat ℓ.val :=
  slowRowsF ℓ * (Λ i * (P i)⁻¹) * (slowRowsF ℓ).transpose
def BF (ℓ : Fin (d + 1)) (i : Mode d) : Rect ℓ.val (d - ℓ.val) :=
  slowRowsF ℓ * (Λ i * (P i)⁻¹) * (fastRowsF ℓ).transpose
def CF (ℓ : Fin (d + 1)) (i : Mode d) : Rect (d - ℓ.val) ℓ.val :=
  fastRowsF ℓ * (Λ i * (P i)⁻¹) * (slowRowsF ℓ).transpose
def DF (ℓ : Fin (d + 1)) (i : Mode d) : Mat (d - ℓ.val) :=
  fastRowsF ℓ * (Λ i * (P i)⁻¹) * (fastRowsF ℓ).transpose
def qF (ℓ : Fin (d + 1)) (i : Mode d) : Rect ℓ.val d := slowRowsF ℓ * P i
def JF (ℓ : Fin (d + 1)) (i : Mode d) : Rect d ℓ.val :=
  (P i)⁻¹ * ((slowRowsF ℓ).transpose - (fastRowsF ℓ).transpose * (DF ℓ i)⁻¹ * CF ℓ i)
def MF (ℓ : Fin (d + 1)) (i : Mode d) : Mat ℓ.val :=
  AF ℓ i - BF ℓ i * (DF ℓ i)⁻¹ * CF ℓ i
def FF (ℓ : Fin (d + 1)) (i : Mode d) : Mat d :=
  (P i)⁻¹ * (fastRowsF ℓ).transpose * fastRowsF ℓ * Λ i
def GF (ℓ : Fin (d + 1)) (i : Mode d) : Mat d :=
  (P i)⁻¹ * (slowRowsF ℓ).transpose * slowRowsF ℓ * Λ i
def KF (ℓ : Fin (d + 1)) (i : Mode d) : Rect (d - ℓ.val) ℓ.val :=
  (DF ℓ i)⁻¹ * CF ℓ i
def TF (ℓ : Fin (d + 1)) (i : Mode d) : Mat d :=
  blockMat ℓ 1 0 (KF ℓ i) 1 * P i
def TF_inv (ℓ : Fin (d + 1)) (i : Mode d) : Mat d :=
  (P i)⁻¹ * blockMat ℓ 1 0 (-KF ℓ i) 1

private lemma FF_eq_F {ℓ : Fin (d + 1)} {i : Mode d} (h : i.1 = ℓ) : FF ℓ i = F i := by
  rcases i with ⟨ℓ', rest⟩; dsimp at h; subst h; rfl

private lemma GF_eq_G {ℓ : Fin (d + 1)} {i : Mode d} (h : i.1 = ℓ) : GF ℓ i = G i := by
  rcases i with ⟨ℓ', rest⟩; dsimp at h; subst h; rfl

private lemma DF_eigenvalues_eq {ℓ : Fin (d + 1)} {i : Mode d} (h : i.1 = ℓ) :
    eigenvalues (DF ℓ i) = eigenvalues (D i) := by
  rcases i with ⟨ℓ', rest⟩; dsimp at h; subst h; rfl

private lemma MF_eigenvalues_eq {ℓ : Fin (d + 1)} {i : Mode d} (h : i.1 = ℓ) :
    eigenvalues (MF ℓ i) = eigenvalues (M i) := by
  rcases i with ⟨ℓ', rest⟩; dsimp at h; subst h; rfl

private lemma proj_eq_JF_mul_qF {ℓ : Fin (d + 1)} {i : Mode d} (h : i.1 = ℓ) :
    proj i = JF ℓ i * qF ℓ i := by
  rcases i with ⟨ℓ', rest⟩; dsimp at h; subst h; rfl

private lemma J_exp_M_q_eq_F {ℓ : Fin (d + 1)} {i : Mode d} (h : i.1 = ℓ) (t : ℝ) :
    J i * exp (t • M i) * q i = JF ℓ i * exp (t • MF ℓ i) * qF ℓ i := by
  rcases i with ⟨ℓ', rest⟩; dsimp at h; subst h; rfl

private lemma continuous_scalar_complex (n : ℕ) :
    Continuous (fun z : ℂ => Matrix.scalar (Fin n) z) := by
  have heq : (fun z : ℂ => Matrix.scalar (Fin n) z) =
      fun z => z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    funext z; ext a b
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [heq]
  exact continuous_id.smul continuous_const

lemma det_D_ne_zero {i : Mode d} (hD : ∀ z ∈ eigenvalues (D i), z.re < 0) :
    (D i).det ≠ 0 := by
  intro hdet
  have h0 : (0 : ℂ) ∈ eigenvalues (D i) := by
    rw [eigenvalues, Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      Matrix.eval_charpoly]
    simp only [map_zero, zero_sub, Matrix.det_neg]
    have hmap : ((D i).map Complex.ofReal).det = ((D i).det : ℂ) :=
      (RingHom.map_det Complex.ofRealHom (D i)).symm
    rw [hmap, hdet, Complex.ofReal_zero, mul_zero]
  have := hD 0 h0
  simp at this

lemma det_DF_ne_zero {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1))
    {i : Mode d} (hi : i ∈ stratum K ℓ) : (DF ℓ i).det ≠ 0 := by
  obtain ⟨hiK, rfl⟩ := hi
  exact det_D_ne_zero (hM.2.2.2 i hiK).2.2.2

lemma P_inv_mul_self {i : Mode d} (hdet : (P i).det ≠ 0) : (P i)⁻¹ * P i = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)

lemma P_mul_inv_self {i : Mode d} (hdet : (P i).det ≠ 0) : P i * (P i)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)

lemma DF_inv_mul_self {ℓ : Fin (d + 1)} {i : Mode d} (hdet : (DF ℓ i).det ≠ 0) :
    (DF ℓ i)⁻¹ * DF ℓ i = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)

lemma DF_mul_inv_self {ℓ : Fin (d + 1)} {i : Mode d} (hdet : (DF ℓ i).det ≠ 0) :
    DF ℓ i * (DF ℓ i)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)

lemma continuousOn_mat_inv {α : Type*} [TopologicalSpace α] {n : ℕ}
    {S : Set α} {f : α → Mat n} (hf : ContinuousOn f S)
    (hdet : ∀ x ∈ S, (f x).det ≠ 0) :
    ContinuousOn (fun x => (f x)⁻¹) S := by
  have hcont_det : ContinuousOn (fun y => (f y).det) S := continuous_id.matrix_det.comp_continuousOn hf
  have hcont_adj : ContinuousOn (fun y => (f y).adjugate) S := by
    have : Continuous (fun M : Mat n => M.adjugate) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Matrix.adjugate_apply]
      exact (continuous_id.matrix_updateRow j (continuous_const)).matrix_det
    exact this.comp_continuousOn hf
  have heq : (fun y => (f y)⁻¹) = fun y => (f y).det⁻¹ • (f y).adjugate := by
    ext y; simp [Matrix.inv_def]
  rw [heq]
  exact (hcont_det.inv₀ hdet).smul hcont_adj

lemma continuousOn_rect_mul {α : Type*} [TopologicalSpace α] {m k n : ℕ}
    {S : Set α} {f : α → Rect m k} {g : α → Rect k n}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun x => f x * g x) S := by
  let B : Rect m k →ₗ[ℝ] Rect k n →ₗ[ℝ] Rect m n :=
    { toFun := fun A =>
        { toFun := fun X => A * X
          map_add' := fun X Y => Matrix.mul_add A X Y
          map_smul' := fun c X => Matrix.mul_smul A c X }
      map_add' := fun A₁ A₂ => by ext X i j; simp [Matrix.add_mul]
      map_smul' := fun c A => by ext X i j; simp [Matrix.smul_mul] }
  let Bc : Rect m k →L[ℝ] Rect k n →L[ℝ] Rect m n :=
    B.mkContinuous₂ 1 fun A X => by
      simpa [B] using Matrix.l2_opNorm_mul A X
  exact Bc.continuous₂.comp_continuousOn (hf.prodMk hg)

lemma continuousOn_P {K : Set (Mode d)} (ℓ : Fin (d + 1)) :
    ContinuousOn P (stratum K ℓ) := (continuous_fst.comp continuous_snd).continuousOn

lemma continuousOn_Λ {K : Set (Mode d)} (ℓ : Fin (d + 1)) :
    ContinuousOn Λ (stratum K ℓ) := (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn

lemma continuousOn_Pinv {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1)) :
    ContinuousOn (fun i => (P i)⁻¹) (stratum K ℓ) :=
  continuousOn_mat_inv (continuousOn_P ℓ) fun i hi => (hM.2.2.2 i hi.1).2.2.1

lemma continuousOn_AF {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1)) :
    ContinuousOn (AF ℓ) (stratum K ℓ) :=
  continuousOn_rect_mul
    (continuousOn_rect_mul continuousOn_const (continuousOn_rect_mul (continuousOn_Λ ℓ) (continuousOn_Pinv hM ℓ)))
    continuousOn_const

lemma continuousOn_BF {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1)) :
    ContinuousOn (BF ℓ) (stratum K ℓ) :=
  continuousOn_rect_mul
    (continuousOn_rect_mul continuousOn_const (continuousOn_rect_mul (continuousOn_Λ ℓ) (continuousOn_Pinv hM ℓ)))
    continuousOn_const

lemma continuousOn_CF {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1)) :
    ContinuousOn (CF ℓ) (stratum K ℓ) :=
  continuousOn_rect_mul
    (continuousOn_rect_mul continuousOn_const (continuousOn_rect_mul (continuousOn_Λ ℓ) (continuousOn_Pinv hM ℓ)))
    continuousOn_const

lemma continuousOn_DF {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1)) :
    ContinuousOn (DF ℓ) (stratum K ℓ) :=
  continuousOn_rect_mul
    (continuousOn_rect_mul continuousOn_const (continuousOn_rect_mul (continuousOn_Λ ℓ) (continuousOn_Pinv hM ℓ)))
    continuousOn_const

lemma continuousOn_DF_inv {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1)) :
    ContinuousOn (fun i => (DF ℓ i)⁻¹) (stratum K ℓ) :=
  continuousOn_mat_inv (continuousOn_DF hM ℓ) fun _ hi => det_DF_ne_zero hM ℓ hi

lemma continuousOn_MF {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1)) :
    ContinuousOn (MF ℓ) (stratum K ℓ) :=
  (continuousOn_AF hM ℓ).sub
    (continuousOn_rect_mul (continuousOn_rect_mul (continuousOn_BF hM ℓ) (continuousOn_DF_inv hM ℓ))
      (continuousOn_CF hM ℓ))

lemma continuousOn_KF {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1)) :
    ContinuousOn (KF ℓ) (stratum K ℓ) :=
  continuousOn_rect_mul (continuousOn_DF_inv hM ℓ) (continuousOn_CF hM ℓ)

lemma continuousOn_qF {K : Set (Mode d)} (ℓ : Fin (d + 1)) :
    ContinuousOn (qF ℓ) (stratum K ℓ) :=
  continuousOn_rect_mul continuousOn_const (continuousOn_P ℓ)

lemma continuousOn_JF {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1)) :
    ContinuousOn (JF ℓ) (stratum K ℓ) :=
  continuousOn_rect_mul (continuousOn_Pinv hM ℓ)
    (continuousOn_const.sub
      (continuousOn_rect_mul (continuousOn_rect_mul continuousOn_const (continuousOn_DF_inv hM ℓ))
        (continuousOn_CF hM ℓ)))

lemma continuousOn_FF {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1)) :
    ContinuousOn (FF ℓ) (stratum K ℓ) :=
  continuousOn_rect_mul
    (continuousOn_rect_mul (continuousOn_rect_mul (continuousOn_Pinv hM ℓ) continuousOn_const)
      continuousOn_const)
    (continuousOn_Λ ℓ)

lemma continuousOn_GF {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1)) :
    ContinuousOn (GF ℓ) (stratum K ℓ) :=
  continuousOn_rect_mul
    (continuousOn_rect_mul (continuousOn_rect_mul (continuousOn_Pinv hM ℓ) continuousOn_const)
      continuousOn_const)
    (continuousOn_Λ ℓ)

lemma continuousOn_F {K : Set (Mode d)} (hM : Model K) : ContinuousOn (F (d := d)) K := by
  intro i hi
  have hcl : IsOpen {j : Mode d | j.1 = i.1} := (isOpen_discrete {i.1}).preimage continuous_fst
  have hmem : stratum K i.1 ∈ 𝓝[K] i :=
    Filter.mem_of_superset (inter_mem (nhdsWithin_le_nhds (hcl.mem_nhds rfl)) self_mem_nhdsWithin)
      fun j hj => ⟨hj.2, hj.1⟩
  have hc := (continuousOn_FF hM i.1).continuousWithinAt ⟨hi, rfl⟩
  exact (hc.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
    (Filter.mem_of_superset hmem fun j hj => (FF_eq_F hj.2).symm)
    (FF_eq_F rfl).symm

lemma continuousOn_G {K : Set (Mode d)} (hM : Model K) : ContinuousOn (G (d := d)) K := by
  intro i hi
  have hcl : IsOpen {j : Mode d | j.1 = i.1} := (isOpen_discrete {i.1}).preimage continuous_fst
  have hmem : stratum K i.1 ∈ 𝓝[K] i :=
    Filter.mem_of_superset (inter_mem (nhdsWithin_le_nhds (hcl.mem_nhds rfl)) self_mem_nhdsWithin)
      fun j hj => ⟨hj.2, hj.1⟩
  have hc := (continuousOn_GF hM i.1).continuousWithinAt ⟨hi, rfl⟩
  exact (hc.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
    (Filter.mem_of_superset hmem fun j hj => (GF_eq_G hj.2).symm)
    (GF_eq_G rfl).symm

lemma TF_mul_TF_inv {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1))
    {i : Mode d} (hi : i ∈ stratum K ℓ) : TF ℓ i * TF_inv ℓ i = 1 := by
  unfold TF TF_inv
  rw [mul_assoc, ← mul_assoc (P i) (P i)⁻¹, P_mul_inv_self (hM.2.2.2 i hi.1).2.2.1,
    Matrix.one_mul, blockMat_mul]
  simp [blockMat_one]

lemma TF_inv_mul_TF {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1))
    {i : Mode d} (hi : i ∈ stratum K ℓ) : TF_inv ℓ i * TF ℓ i = 1 := by
  unfold TF TF_inv
  rw [mul_assoc, ← mul_assoc (blockMat ℓ 1 0 (-KF ℓ i) 1), blockMat_mul]
  simp [blockMat_one, P_inv_mul_self (hM.2.2.2 i hi.1).2.2.1]

lemma conj_FF_eq {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1))
    {i : Mode d} (hi : i ∈ stratum K ℓ) :
    TF ℓ i * FF ℓ i * TF_inv ℓ i = blockMat ℓ 0 0 0 (DF ℓ i) := by
  have hP := P_mul_inv_self (hM.2.2.2 i hi.1).2.2.1
  have hD := DF_mul_inv_self (det_DF_ne_zero hM ℓ hi)
  have hF_mid : P i * FF ℓ i * (P i)⁻¹ = blockMat ℓ 0 0 (CF ℓ i) (DF ℓ i) := by
    simp only [FF, blockMat, CF, DF, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    rw [show P i * ((P i)⁻¹ * (fastRowsF ℓ).transpose * fastRowsF ℓ * Λ i) * (P i)⁻¹ =
        (P i * (P i)⁻¹) * (fastRowsF ℓ).transpose * (fastRowsF ℓ * (Λ i * (P i)⁻¹)) by
        simp only [Matrix.mul_assoc], hP, Matrix.one_mul]
    calc (fastRowsF ℓ).transpose * (fastRowsF ℓ * (Λ i * (P i)⁻¹))
        = (fastRowsF ℓ).transpose * (fastRowsF ℓ * (Λ i * (P i)⁻¹)) * 1 := by simp
      _ = (fastRowsF ℓ).transpose * (fastRowsF ℓ * (Λ i * (P i)⁻¹)) *
          ((slowRowsF ℓ).transpose * slowRowsF ℓ + (fastRowsF ℓ).transpose * fastRowsF ℓ) := by
            rw [slow_add_fast_proj ℓ]
      _ = _ := by simp only [Matrix.mul_add, Matrix.mul_assoc]
  unfold TF TF_inv
  calc blockMat ℓ 1 0 (KF ℓ i) 1 * P i * FF ℓ i * ((P i)⁻¹ * blockMat ℓ 1 0 (-KF ℓ i) 1)
      = blockMat ℓ 1 0 (KF ℓ i) 1 * (P i * FF ℓ i * (P i)⁻¹) * blockMat ℓ 1 0 (-KF ℓ i) 1 := by
          simp only [Matrix.mul_assoc]
    _ = blockMat ℓ 1 0 (KF ℓ i) 1 * blockMat ℓ 0 0 (CF ℓ i) (DF ℓ i) *
          blockMat ℓ 1 0 (-KF ℓ i) 1 := by rw [hF_mid]
    _ = blockMat ℓ 0 0 0 (DF ℓ i) := by
          rw [blockMat_mul, blockMat_mul]
          congr 1
          · simp
          · simp
          · simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_neg, add_zero, zero_add, KF]
            rw [← Matrix.mul_assoc (DF ℓ i), hD, Matrix.one_mul, add_neg_cancel]
          · simp

lemma conj_GF_eq {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1))
    {i : Mode d} (hi : i ∈ stratum K ℓ) :
    TF ℓ i * GF ℓ i * TF_inv ℓ i =
      blockMat ℓ (MF ℓ i) (BF ℓ i) (KF ℓ i * MF ℓ i) (KF ℓ i * BF ℓ i) := by
  have hP := P_mul_inv_self (hM.2.2.2 i hi.1).2.2.1
  have hG_mid : P i * GF ℓ i * (P i)⁻¹ = blockMat ℓ (AF ℓ i) (BF ℓ i) 0 0 := by
    simp only [GF, blockMat, AF, BF, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    rw [show P i * ((P i)⁻¹ * (slowRowsF ℓ).transpose * slowRowsF ℓ * Λ i) * (P i)⁻¹ =
        (P i * (P i)⁻¹) * (slowRowsF ℓ).transpose * (slowRowsF ℓ * (Λ i * (P i)⁻¹)) by
        simp only [Matrix.mul_assoc], hP, Matrix.one_mul]
    calc (slowRowsF ℓ).transpose * (slowRowsF ℓ * (Λ i * (P i)⁻¹))
        = (slowRowsF ℓ).transpose * (slowRowsF ℓ * (Λ i * (P i)⁻¹)) * 1 := by simp
      _ = (slowRowsF ℓ).transpose * (slowRowsF ℓ * (Λ i * (P i)⁻¹)) *
          ((slowRowsF ℓ).transpose * slowRowsF ℓ + (fastRowsF ℓ).transpose * fastRowsF ℓ) := by
            rw [slow_add_fast_proj ℓ]
      _ = _ := by simp only [Matrix.mul_add, Matrix.mul_assoc]
  unfold TF TF_inv
  calc blockMat ℓ 1 0 (KF ℓ i) 1 * P i * GF ℓ i * ((P i)⁻¹ * blockMat ℓ 1 0 (-KF ℓ i) 1)
      = blockMat ℓ 1 0 (KF ℓ i) 1 * (P i * GF ℓ i * (P i)⁻¹) * blockMat ℓ 1 0 (-KF ℓ i) 1 := by
          simp only [Matrix.mul_assoc]
    _ = blockMat ℓ 1 0 (KF ℓ i) 1 * blockMat ℓ (AF ℓ i) (BF ℓ i) 0 0 *
          blockMat ℓ 1 0 (-KF ℓ i) 1 := by rw [hG_mid]
    _ = blockMat ℓ (MF ℓ i) (BF ℓ i) (KF ℓ i * MF ℓ i) (KF ℓ i * BF ℓ i) := by
          rw [blockMat_mul, blockMat_mul]
          congr 1
          · simp [MF, KF, sub_eq_add_neg, Matrix.mul_assoc]
          · simp
          · simp [MF, KF, sub_eq_add_neg, Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_neg]
          · simp

private lemma TF_mul_JF {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1))
    {i : Mode d} (hi : i ∈ stratum K ℓ) : TF ℓ i * JF ℓ i = (slowRowsF ℓ).transpose := by
  have hP := P_mul_inv_self (hM.2.2.2 i hi.1).2.2.1
  have hJF : JF ℓ i = (P i)⁻¹ * blockMat ℓ 1 0 (-KF ℓ i) 1 * (slowRowsF ℓ).transpose := by
    unfold JF blockMat
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc, slowRowsF_mul_transpose, fastRowsF_mul_slowRowsF_transpose,
      sub_eq_add_neg, KF]
  rw [hJF]
  unfold TF
  calc blockMat ℓ 1 0 (KF ℓ i) 1 * P i * ((P i)⁻¹ * blockMat ℓ 1 0 (-KF ℓ i) 1 * (slowRowsF ℓ).transpose)
      = blockMat ℓ 1 0 (KF ℓ i) 1 * (P i * (P i)⁻¹) * blockMat ℓ 1 0 (-KF ℓ i) 1 *
          (slowRowsF ℓ).transpose := by simp only [Matrix.mul_assoc]
    _ = blockMat ℓ 1 0 (KF ℓ i) 1 * blockMat ℓ 1 0 (-KF ℓ i) 1 * (slowRowsF ℓ).transpose := by
          rw [hP, Matrix.mul_one]
    _ = (slowRowsF ℓ).transpose := by
          rw [blockMat_mul]; simp [blockMat_one]

private lemma qF_mul_TF_inv {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1))
    {i : Mode d} (hi : i ∈ stratum K ℓ) : qF ℓ i * TF_inv ℓ i = slowRowsF ℓ := by
  have hP := P_mul_inv_self (hM.2.2.2 i hi.1).2.2.1
  unfold qF TF_inv
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P i) (P i)⁻¹, hP, Matrix.one_mul, slowRowsF_mul_blockMat]
  simp

lemma conj_proj_eq {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1))
    {i : Mode d} (hi : i ∈ stratum K ℓ) :
    TF ℓ i * (JF ℓ i * qF ℓ i) * TF_inv ℓ i = blockMat ℓ 1 0 0 0 := by
  calc TF ℓ i * (JF ℓ i * qF ℓ i) * TF_inv ℓ i
      = (TF ℓ i * JF ℓ i) * (qF ℓ i * TF_inv ℓ i) := by simp only [Matrix.mul_assoc]
    _ = (slowRowsF ℓ).transpose * slowRowsF ℓ := by rw [TF_mul_JF hM ℓ hi, qF_mul_TF_inv hM ℓ hi]
    _ = blockMat ℓ 1 0 0 0 := by simp [blockMat]

lemma q_mul_J {K : Set (Mode d)} (hM : Model K) {i : Mode d} (hi : i ∈ K) :
    q i * J i = 1 := by
  unfold q J
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P i) (P i)⁻¹, P_mul_inv_self (hM.2.2.2 i hi).2.2.1,
    Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc, slowRows_eq_F, fastRows_eq_F,
    slowRowsF_mul_transpose, ← Matrix.mul_assoc,
    slowRowsF_mul_fastRowsF_transpose]
  simp

lemma exp_conj_TF {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1))
    {i : Mode d} (hi : i ∈ stratum K ℓ) (X : Mat d) :
    TF ℓ i * exp X * TF_inv ℓ i = exp (TF ℓ i * X * TF_inv ℓ i) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
  let u : (Mat d)ˣ := ⟨TF ℓ i, TF_inv ℓ i, TF_mul_TF_inv hM ℓ hi, TF_inv_mul_TF hM ℓ hi⟩
  exact (NormedSpace.exp_units_conj u X).symm

/-! ### `slowMax` finiteness and attainment -/

lemma norm_eigenvalue_le_norm {n : ℕ} [NeZero n] (X : Mat n) {z : ℂ} (hz : z ∈ eigenvalues X) :
    ‖z‖ ≤ ‖X‖ := by
  have heig : Module.End.HasEigenvalue (matComplex X).toLin' z := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum]
    change z ∈ spectrum ℂ ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)) (matComplex X))
    rwa [AlgEquiv.spectrum_eq]
  obtain ⟨v, hv_mem, hv_ne⟩ := heig.exists_hasEigenvector
  have hXv : matComplex X *ᵥ v = z • v := by
    simpa [Matrix.toLin'_apply] using Module.End.mem_eigenspace_iff.mp hv_mem
  let wu : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j => (v j).re)
  let wy : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j => (v j).im)
  have hsq : ∀ w : Fin n → ℂ,
      ‖WithLp.toLp 2 (fun j => (w j).re)‖ ^ 2 + ‖WithLp.toLp 2 (fun j => (w j).im)‖ ^ 2 =
        ∑ j : Fin n, ‖w j‖ ^ 2 := by
    intro w
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hpos : 0 < ‖wu‖ ^ 2 + ‖wy‖ ^ 2 := by
    by_contra h0; push Not at h0
    have hu0 : wu = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg wu, norm_nonneg wy])
    have hy0 : wy = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg wu, norm_nonneg wy])
    apply hv_ne; ext j; apply Complex.ext
    · exact congrFun (congrArg WithLp.ofLp hu0) j
    · exact congrFun (congrArg WithLp.ofLp hy0) j
  have hre : (fun j => ((matComplex X *ᵥ v) j).re) = X *ᵥ (fun j => (v j).re) := by
    ext j; rw [matComplex_mulVec_ofReal]; simp
  have him : (fun j => ((matComplex X *ᵥ v) j).im) = X *ᵥ (fun j => (v j).im) := by
    ext j; rw [matComplex_mulVec_ofReal]; simp
  have hlhs : ‖WithLp.toLp 2 (X *ᵥ (fun j => (v j).re))‖ ^ 2 +
      ‖WithLp.toLp 2 (X *ᵥ (fun j => (v j).im))‖ ^ 2 = ‖z‖ ^ 2 * (‖wu‖ ^ 2 + ‖wy‖ ^ 2) := by
    rw [← hre, ← him, hsq, hXv, hsq v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [norm_mul, mul_pow]
  have h1 : ‖WithLp.toLp 2 (X *ᵥ (fun j => (v j).re))‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖wu‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((toCLM X).le_opNorm wu) 2
  have h2 : ‖WithLp.toLp 2 (X *ᵥ (fun j => (v j).im))‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖wy‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((toCLM X).le_opNorm wy) 2
  have hsq_le : ‖z‖ ^ 2 ≤ ‖X‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg z, norm_nonneg X]

lemma slowMax_eq_coe_and_attained {K : Set (Mode d)} (hM : Model K) :
    ∃ (a : ℝ) (i : Mode d) (z : ℂ),
      slowMax K = (a : EReal) ∧ i ∈ K ∧ z ∈ eigenvalues (M i) ∧ z.re = a := by
  have hstr_att : ∀ ℓ : Fin (d + 1), (stratum K ℓ).Nonempty →
      ∃ (aℓ : ℝ) (i : Mode d) (z : ℂ),
        i ∈ stratum K ℓ ∧ z ∈ eigenvalues (M i) ∧ z.re = aℓ ∧
        ∀ j ∈ stratum K ℓ, ∀ w ∈ eigenvalues (M j), w.re ≤ aℓ := by
    intro ℓ hne
    obtain ⟨i₀, hi₀⟩ := hne
    have hℓ_pos : 1 ≤ ℓ.val := by
      have := (hM.2.2.2 i₀ hi₀.1).1; simpa [ell, hi₀.2] using this
    letI : NeZero ℓ.val := ⟨by omega⟩
    let S : Set (Mode d × ℂ) := {p | p.1 ∈ stratum K ℓ ∧ p.2 ∈ eigenvalues (MF ℓ p.1)}
    have hS_ne : S.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ
        (matComplex (MF ℓ i₀))
      exact ⟨(i₀, z₀), hi₀, hz₀⟩
    obtain ⟨R, hR⟩ := ((isCompact_stratum hM.2.2.1 ℓ).image_of_continuousOn
      (continuousOn_MF hM ℓ)).isBounded.subset_closedBall (0 : Mat ℓ.val)
    have hS_bdd : ∀ p ∈ S, ‖p.2‖ ≤ max R 0 := fun p hp => by
      have hm := hR ⟨p.1, hp.1, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact (norm_eigenvalue_le_norm (MF ℓ p.1) hp.2).trans (hm.trans (le_max_left _ _))
    have hS_comp : IsCompact S := by
      refine (isCompact_stratum hM.2.2.1 ℓ |>.prod
        (isCompact_closedBall (0 : ℂ) (max R 0))).of_isClosed_subset ?_ ?_
      · have hcont_det : ContinuousOn (fun p : Mode d × ℂ =>
            (Matrix.scalar (Fin ℓ.val) p.2 - matComplex (MF ℓ p.1)).det)
            (stratum K ℓ ×ˢ Set.univ) := by
          have h1 : ContinuousOn (fun p : Mode d × ℂ => Matrix.scalar (Fin ℓ.val) p.2)
              (stratum K ℓ ×ˢ Set.univ) :=
            ((continuous_scalar_complex ℓ.val).comp continuous_snd).continuousOn
          have h2 : ContinuousOn (fun p : Mode d × ℂ => matComplex (MF ℓ p.1))
              (stratum K ℓ ×ˢ Set.univ) := by
            have hc : Continuous (matComplex (n := ℓ.val)) :=
              continuous_pi fun a => continuous_pi fun b =>
                Complex.continuous_ofReal.comp ((continuous_apply b).comp (continuous_apply a))
            exact hc.comp_continuousOn
              ((continuousOn_MF hM ℓ).comp continuous_fst.continuousOn (fun _ hp => hp.1))
          exact continuous_id.matrix_det.comp_continuousOn (h1.sub h2)
        have hSeq : S = {p ∈ stratum K ℓ ×ˢ Set.univ |
            (Matrix.scalar (Fin ℓ.val) p.2 - matComplex (MF ℓ p.1)).det = 0} := by
          ext p; constructor
          · rintro ⟨hp1, hp2⟩
            refine ⟨⟨hp1, trivial⟩, ?_⟩
            rw [← Matrix.eval_charpoly]
            exact Polynomial.IsRoot.def.mp (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hp2)
          · rintro ⟨⟨hp1, _⟩, hd⟩
            refine ⟨hp1, ?_⟩
            rw [eigenvalues, Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
              Matrix.eval_charpoly]
            exact hd
        rw [hSeq]
        exact hcont_det.preimage_isClosed_of_isClosed
          ((isCompact_stratum hM.2.2.1 ℓ).isClosed.prod isClosed_univ) isClosed_singleton
      · intro p hp
        exact ⟨hp.1, by rw [Metric.mem_closedBall, dist_zero_right]; exact hS_bdd p hp⟩
    obtain ⟨p₀, hp₀, hmax⟩ := hS_comp.exists_isMaxOn hS_ne
      (Complex.continuous_re.comp continuous_snd).continuousOn
    refine ⟨p₀.2.re, p₀.1, p₀.2, hp₀.1, ?_, rfl, fun j hj w hw => ?_⟩
    · rw [← MF_eigenvalues_eq hp₀.1.2]; exact hp₀.2
    · exact hmax (show (j, w) ∈ S from ⟨hj, by rw [MF_eigenvalues_eq hj.2]; exact hw⟩)
  classical
  let active : Finset (Fin (d + 1)) := Finset.univ.filter fun ℓ => (stratum K ℓ).Nonempty
  have hact_ne : active.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hM.2.1
    exact ⟨i₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i₀, hi₀, rfl⟩⟩⟩
  choose aℓ iℓ zℓ hiℓ hzℓ hreℓ hleℓ using
    fun ℓ : active => hstr_att ℓ.val (Finset.mem_filter.mp ℓ.property).2
  obtain ⟨ℓ₀, _, hmaxℓ⟩ := Finset.exists_max_image (Finset.univ : Finset active) aℓ
    (by obtain ⟨ℓ, hℓ⟩ := hact_ne; exact ⟨⟨ℓ, hℓ⟩, Finset.mem_univ _⟩)
  refine ⟨aℓ ℓ₀, iℓ ℓ₀, zℓ ℓ₀, ?_, (hiℓ ℓ₀).1, hzℓ ℓ₀, hreℓ ℓ₀⟩
  apply le_antisymm
  · refine iSup_le fun j => iSup_le fun w => EReal.coe_le_coe_iff.mpr ?_
    let ℓj : active := ⟨j.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j.val, j.property, rfl⟩⟩⟩
    exact (hleℓ ℓj j.val ⟨j.property, rfl⟩ w.val w.property).trans (hmaxℓ ℓj (Finset.mem_univ _))
  · exact le_iSup_of_le ⟨iℓ ℓ₀, (hiℓ ℓ₀).1⟩
      (le_iSup_of_le ⟨zℓ ℓ₀, hzℓ ℓ₀⟩ (by rw [hreℓ ℓ₀]))

/-! ### Lemma 2.2: Uniform fast decay and perturbed single-dwell bounds -/

/-- Uniform exponential decay of `exp (s • F i) - proj i` over compact `K` under `Model K`. -/
lemma single_dwell_fast_decay {K : Set (Mode d)} (hM : Model K) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ i ∈ K, ∀ s : ℝ, 0 ≤ s → ‖exp (s • F i) - proj i‖ ≤ C * Real.exp (-γ * s) := by
  have hstr : ∀ ℓ : Fin (d + 1), ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ i ∈ stratum K ℓ, ∀ s : ℝ, 0 ≤ s →
        ‖exp (s • F i) - proj i‖ ≤ C * Real.exp (-γ * s) := by
    intro ℓ
    by_cases hne : (stratum K ℓ).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hfast_pos : 1 ≤ d - ℓ.val := by
        have hlt : i₀.1.val < d := (hM.2.2.2 i₀ hi₀.1).2.1
        have heq : i₀.1.val = ℓ.val := congrArg Fin.val hi₀.2
        omega
      let : NeZero (d - ℓ.val) := ⟨by omega⟩
      have hcomp := isCompact_stratum hM.2.2.1 ℓ
      -- Uniform negative upper bound on fast spectral abscissae on this stratum
      have hgap : ∃ γ : ℝ, 0 < γ ∧ ∀ i ∈ stratum K ℓ, ∀ z ∈ eigenvalues (DF ℓ i), z.re < -γ := by
        let S : Set (Mode d × ℂ) := {p | p.1 ∈ stratum K ℓ ∧ p.2 ∈ eigenvalues (DF ℓ p.1)}
        have hS_ne : S.Nonempty := by
          obtain ⟨z₀, hz₀⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ
            (matComplex (DF ℓ i₀))
          exact ⟨(i₀, z₀), hi₀, hz₀⟩
        obtain ⟨R, hR⟩ := (hcomp.image_of_continuousOn
          (continuousOn_DF hM ℓ)).isBounded.subset_closedBall (0 : Mat (d - ℓ.val))
        have hS_comp : IsCompact S := by
          refine (hcomp.prod (isCompact_closedBall (0 : ℂ) (max R 0))).of_isClosed_subset ?_ ?_
          · have hcont_det : ContinuousOn (fun p : Mode d × ℂ =>
                (Matrix.scalar (Fin (d - ℓ.val)) p.2 - matComplex (DF ℓ p.1)).det)
                (stratum K ℓ ×ˢ Set.univ) := by
              have h1 : ContinuousOn (fun p : Mode d × ℂ => Matrix.scalar (Fin (d - ℓ.val)) p.2)
                  (stratum K ℓ ×ˢ Set.univ) :=
                ((continuous_scalar_complex (d - ℓ.val)).comp continuous_snd).continuousOn
              have h2 : ContinuousOn (fun p : Mode d × ℂ => matComplex (DF ℓ p.1))
                  (stratum K ℓ ×ˢ Set.univ) := by
                have hc : Continuous (matComplex (n := d - ℓ.val)) :=
                  continuous_pi fun a => continuous_pi fun b =>
                    Complex.continuous_ofReal.comp ((continuous_apply b).comp (continuous_apply a))
                exact hc.comp_continuousOn
                  ((continuousOn_DF hM ℓ).comp continuous_fst.continuousOn (fun _ hp => hp.1))
              exact continuous_id.matrix_det.comp_continuousOn (h1.sub h2)
            have hSeq : S = {p ∈ stratum K ℓ ×ˢ Set.univ |
                (Matrix.scalar (Fin (d - ℓ.val)) p.2 - matComplex (DF ℓ p.1)).det = 0} := by
              ext p; constructor
              · rintro ⟨hp1, hp2⟩
                refine ⟨⟨hp1, trivial⟩, ?_⟩
                rw [← Matrix.eval_charpoly]
                exact Polynomial.IsRoot.def.mp (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hp2)
              · rintro ⟨⟨hp1, _⟩, hd⟩
                refine ⟨hp1, ?_⟩
                rw [eigenvalues, Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
                  Matrix.eval_charpoly]
                exact hd
            rw [hSeq]
            exact hcont_det.preimage_isClosed_of_isClosed (hcomp.isClosed.prod isClosed_univ)
              isClosed_singleton
          · intro p hp
            have hm := hR ⟨p.1, hp.1, rfl⟩
            rw [Metric.mem_closedBall, dist_zero_right] at hm
            exact ⟨hp.1, by rw [Metric.mem_closedBall, dist_zero_right]
                            exact (norm_eigenvalue_le_norm _ hp.2).trans (hm.trans (le_max_left _ _))⟩
        obtain ⟨p₀, hp₀, hmax⟩ := hS_comp.exists_isMaxOn hS_ne
          (Complex.continuous_re.comp continuous_snd).continuousOn
        have hneg : p₀.2.re < 0 :=
          (hM.2.2.2 p₀.1 hp₀.1.1).2.2.2 p₀.2 (by rw [← DF_eigenvalues_eq hp₀.1.2]; exact hp₀.2)
        refine ⟨-p₀.2.re / 2, by linarith, fun i hi z hz => ?_⟩
        have hle : z.re ≤ p₀.2.re := hmax (show (i, z) ∈ S from ⟨hi, hz⟩)
        linarith
      obtain ⟨γ, hγpos, hγ⟩ := hgap
      obtain ⟨CD, hCD, hCD_bd⟩ := uniform_exp_bound_of_compact hcomp (continuousOn_DF hM ℓ) hγ
      have hcont_T : ContinuousOn (TF ℓ) (stratum K ℓ) := by
        unfold TF
        refine continuousOn_rect_mul ?_ (continuousOn_P ℓ)
        unfold blockMat
        exact (((continuousOn_const.add continuousOn_const).add
          (continuousOn_rect_mul (continuousOn_rect_mul continuousOn_const (continuousOn_KF hM ℓ))
            continuousOn_const)).add continuousOn_const)
      have hcont_Tinv : ContinuousOn (TF_inv ℓ) (stratum K ℓ) := by
        unfold TF_inv
        refine continuousOn_rect_mul (continuousOn_Pinv hM ℓ) ?_
        unfold blockMat
        exact (((continuousOn_const.add continuousOn_const).add
          (continuousOn_rect_mul (continuousOn_rect_mul continuousOn_const (continuousOn_KF hM ℓ).neg)
            continuousOn_const)).add continuousOn_const)
      obtain ⟨RT, hRT⟩ := (hcomp.image_of_continuousOn hcont_T).isBounded.subset_closedBall (0 : Mat d)
      obtain ⟨RTi, hRTi⟩ := (hcomp.image_of_continuousOn hcont_Tinv).isBounded.subset_closedBall (0 : Mat d)
      let MT := max RT 1
      let MTi := max RTi 1
      refine ⟨MTi * CD * MT, γ, by positivity, hγpos, fun i hi s hs => ?_⟩
      rw [← FF_eq_F hi.2, proj_eq_JF_mul_qF hi.2]
      have hconj : TF ℓ i * (exp (s • FF ℓ i) - JF ℓ i * qF ℓ i) * TF_inv ℓ i =
          blockMat ℓ 0 0 0 (exp (s • DF ℓ i)) := by
        rw [mul_sub, sub_mul, exp_conj_TF hM ℓ hi, conj_proj_eq hM ℓ hi,
          show TF ℓ i * (s • FF ℓ i) * TF_inv ℓ i = s • (TF ℓ i * FF ℓ i * TF_inv ℓ i) by
            simp,
          conj_FF_eq hM ℓ hi, blockMat_smul]
        simp only [smul_zero]
        rw [blockMat_exp_diag,
          show exp (0 : Mat ℓ.val) = 1 from by
            let := NormedAlgebra.restrictScalars ℚ ℝ (Mat ℓ.val)
            exact NormedSpace.exp_zero]
        simp [blockMat]
      have hrecover : exp (s • FF ℓ i) - JF ℓ i * qF ℓ i =
          TF_inv ℓ i * blockMat ℓ 0 0 0 (exp (s • DF ℓ i)) * TF ℓ i := by
        rw [← hconj, ← mul_assoc (TF_inv ℓ i), ← mul_assoc (TF_inv ℓ i),
          TF_inv_mul_TF hM ℓ hi, Matrix.one_mul, mul_assoc, TF_inv_mul_TF hM ℓ hi, Matrix.mul_one]
      have hT_n : ‖TF ℓ i‖ ≤ MT := by
        have hm := hRT ⟨i, hi, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hm
        exact hm.trans (le_max_left _ _)
      have hTi_n : ‖TF_inv ℓ i‖ ≤ MTi := by
        have hm := hRTi ⟨i, hi, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hm
        exact hm.trans (le_max_left _ _)
      rw [hrecover]
      calc ‖TF_inv ℓ i * blockMat ℓ 0 0 0 (exp (s • DF ℓ i)) * TF ℓ i‖
          ≤ ‖TF_inv ℓ i‖ * ‖blockMat ℓ 0 0 0 (exp (s • DF ℓ i))‖ * ‖TF ℓ i‖ :=
            (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ MTi * ‖exp (s • DF ℓ i)‖ * MT := by
            gcongr
            simpa using blockMat_norm_le ℓ 0 0 0 (exp (s • DF ℓ i))
        _ ≤ MTi * (CD * Real.exp (-γ * s)) * MT := by
            gcongr; exact hCD_bd i hi s hs
        _ = MTi * CD * MT * Real.exp (-γ * s) := by ring
    · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun i hi => (hne ⟨i, hi⟩).elim⟩
  choose Cℓ γℓ hCℓ hγℓ hbdℓ using hstr
  let γ := (Finset.univ : Finset (Fin (d + 1))).inf' Finset.univ_nonempty γℓ
  have hγpos : 0 < γ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ℓ _ => hγℓ ℓ
  let C := ∑ ℓ : Fin (d + 1), Cℓ ℓ
  have hCpos : 0 < C := Finset.sum_pos (fun ℓ _ => hCℓ ℓ) Finset.univ_nonempty
  refine ⟨C, γ, hCpos, hγpos, fun i hi s hs => ?_⟩
  calc ‖exp (s • F i) - proj i‖
      ≤ Cℓ i.1 * Real.exp (-γℓ i.1 * s) := hbdℓ i.1 i ⟨hi, rfl⟩ s hs
    _ ≤ C * Real.exp (-γ * s) := by
        refine mul_le_mul (Finset.single_le_sum (fun ℓ _ => (hCℓ ℓ).le) (Finset.mem_univ _))
          (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hCpos.le
        have : γ ≤ γℓ i.1 := Finset.inf'_le _ (Finset.mem_univ _)
        nlinarith

lemma single_dwell_fast_bound {K : Set (Mode d)} (hM : Model K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ∈ K, ∀ s : ℝ, 0 ≤ s → ‖exp (s • F i)‖ ≤ C := by
  obtain ⟨C₁, γ, hC₁, hγ, hdec⟩ := single_dwell_fast_decay hM
  have hproj_bd : ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ i ∈ K, ‖proj i‖ ≤ Cp := by
    have hstr : ∀ ℓ : Fin (d + 1), ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ i ∈ stratum K ℓ, ‖proj i‖ ≤ Cp := by
      intro ℓ
      have hcont : ContinuousOn (fun i => JF ℓ i * qF ℓ i) (stratum K ℓ) :=
        continuousOn_rect_mul (continuousOn_JF hM ℓ) (continuousOn_qF ℓ)
      obtain ⟨R, hR⟩ := ((isCompact_stratum hM.2.2.1 ℓ).image_of_continuousOn hcont).isBounded.subset_closedBall (0 : Mat d)
      refine ⟨max R 0, le_max_right _ _, fun i hi => ?_⟩
      have hm := hR ⟨i, hi, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      rw [proj_eq_JF_mul_qF hi.2]; exact hm.trans (le_max_left _ _)
    choose Cp hCp hCp_bd using hstr
    refine ⟨∑ ℓ : Fin (d + 1), Cp ℓ, Finset.sum_nonneg fun ℓ _ => hCp ℓ, fun i hi =>
      (hCp_bd i.1 i ⟨hi, rfl⟩).trans (Finset.single_le_sum (fun ℓ _ => hCp ℓ) (Finset.mem_univ _))⟩
  obtain ⟨Cp, hCp, hCp_bd⟩ := hproj_bd
  refine ⟨max 1 (C₁ + Cp), le_max_left _ _, fun i hi s hs => ?_⟩
  calc ‖exp (s • F i)‖
      = ‖(exp (s • F i) - proj i) + proj i‖ := by rw [sub_add_cancel]
    _ ≤ ‖exp (s • F i) - proj i‖ + ‖proj i‖ := norm_add_le _ _
    _ ≤ C₁ * Real.exp (-γ * s) + Cp := add_le_add (hdec i hi s hs) (hCp_bd i hi)
    _ ≤ C₁ * 1 + Cp := by gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith)
    _ ≤ max 1 (C₁ + Cp) := by linarith [le_max_right 1 (C₁ + Cp)]

/-- Full Lemma 2.2 on a single stratum in `T_i`-coordinates: gives the exact weighted
`(x, z)` variation-of-constants estimate `(2.5a)` for all three corollaries. -/
private lemma stratum_dwell_estimates {K : Set (Mode d)} (hM : Model K) (ℓ : Fin (d + 1))
    {r : ℝ} (hr : slowMax K < (r : EReal)) :
    ∃ (C_exp C_slow γ δ : ℝ),
      0 < C_exp ∧ 0 < C_slow ∧ 0 < γ ∧ 0 < δ ∧
      ∀ ε : ℝ, 0 < ε → ε < δ → ∀ i ∈ stratum K ℓ,
        (∀ t : ℝ, 0 ≤ t → ‖exp (t • physical ε i)‖ ≤ C_exp * Real.exp (r * t)) ∧
        (∀ t : ℝ, 0 ≤ t →
          ‖exp (t • physical ε i) - J i * exp (t • M i) * q i‖ ≤
            C_slow * (Real.exp (-γ * t / (2 * ε)) + ε) * Real.exp (r * t)) := by
  by_cases hne : (stratum K ℓ).Nonempty
  · obtain ⟨i₀, hi₀⟩ := hne
    have hℓ_pos : 1 ≤ ℓ.val := by
      have := (hM.2.2.2 i₀ hi₀.1).1; simpa [ell, hi₀.2] using this
    have hfast_pos : 1 ≤ d - ℓ.val := by
      have hlt : i₀.1.val < d := (hM.2.2.2 i₀ hi₀.1).2.1
      have heq : i₀.1.val = ℓ.val := congrArg Fin.val hi₀.2
      omega
    let : NeZero ℓ.val := ⟨by omega⟩
    let : NeZero (d - ℓ.val) := ⟨by omega⟩
    let : NeZero d := ⟨by omega⟩
    obtain ⟨a, _, _, ha_eq, _, _, _⟩ := slowMax_eq_coe_and_attained hM
    have har : a < r := EReal.coe_lt_coe_iff.mp (ha_eq ▸ hr)
    let r' := (a + r) / 2
    have har' : a < r' := by simp only [r']; linarith
    have hr'r : r' < r := by simp only [r']; linarith
    have hcomp := isCompact_stratum hM.2.2.1 ℓ
    have hM_spec : ∀ i ∈ stratum K ℓ, ∀ z ∈ eigenvalues (MF ℓ i), z.re < r' := by
      intro i hi z hz
      have hle : (z.re : EReal) ≤ slowMax K :=
        le_iSup_of_le ⟨i, hi.1⟩ (le_iSup_of_le ⟨z, by rwa [← MF_eigenvalues_eq hi.2]⟩ le_rfl)
      rw [ha_eq] at hle
      exact (EReal.coe_le_coe_iff.mp hle).trans_lt har'
    obtain ⟨CM, hCM, hCM_bd⟩ := uniform_exp_bound_of_compact hcomp (continuousOn_MF hM ℓ) hM_spec
    have hD_gap : ∃ γ : ℝ, 0 < γ ∧ ∀ i ∈ stratum K ℓ, ∀ z ∈ eigenvalues (DF ℓ i), z.re < -γ := by
      let S : Set (Mode d × ℂ) := {p | p.1 ∈ stratum K ℓ ∧ p.2 ∈ eigenvalues (DF ℓ p.1)}
      have hS_ne : S.Nonempty := by
        obtain ⟨z₀, hz₀⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (matComplex (DF ℓ i₀))
        exact ⟨(i₀, z₀), hi₀, hz₀⟩
      obtain ⟨R, hR⟩ := (hcomp.image_of_continuousOn (continuousOn_DF hM ℓ)).isBounded.subset_closedBall (0 : Mat (d - ℓ.val))
      have hS_comp : IsCompact S := by
        refine (hcomp.prod (isCompact_closedBall (0 : ℂ) (max R 0))).of_isClosed_subset ?_ ?_
        · have hcont_det : ContinuousOn (fun p : Mode d × ℂ =>
              (Matrix.scalar (Fin (d - ℓ.val)) p.2 - matComplex (DF ℓ p.1)).det)
              (stratum K ℓ ×ˢ Set.univ) := by
            have h1 : ContinuousOn (fun p : Mode d × ℂ => Matrix.scalar (Fin (d - ℓ.val)) p.2)
                (stratum K ℓ ×ˢ Set.univ) :=
              ((continuous_scalar_complex (d - ℓ.val)).comp continuous_snd).continuousOn
            have h2 : ContinuousOn (fun p : Mode d × ℂ => matComplex (DF ℓ p.1))
                (stratum K ℓ ×ˢ Set.univ) := by
              have hc : Continuous (matComplex (n := d - ℓ.val)) :=
                continuous_pi fun a => continuous_pi fun b =>
                  Complex.continuous_ofReal.comp ((continuous_apply b).comp (continuous_apply a))
              exact hc.comp_continuousOn
                ((continuousOn_DF hM ℓ).comp continuous_fst.continuousOn (fun _ hp => hp.1))
            exact continuous_id.matrix_det.comp_continuousOn (h1.sub h2)
          have hSeq : S = {p ∈ stratum K ℓ ×ˢ Set.univ |
              (Matrix.scalar (Fin (d - ℓ.val)) p.2 - matComplex (DF ℓ p.1)).det = 0} := by
            ext p; constructor
            · rintro ⟨hp1, hp2⟩
              exact ⟨⟨hp1, trivial⟩, by
                rw [← Matrix.eval_charpoly]
                exact Polynomial.IsRoot.def.mp (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hp2)⟩
            · rintro ⟨⟨hp1, _⟩, hd⟩
              exact ⟨hp1, by
                rw [eigenvalues, Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
                  Matrix.eval_charpoly]
                exact hd⟩
          rw [hSeq]
          exact hcont_det.preimage_isClosed_of_isClosed (hcomp.isClosed.prod isClosed_univ) isClosed_singleton
        · intro p hp
          have hm := hR ⟨p.1, hp.1, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right] at hm
          exact ⟨hp.1, by rw [Metric.mem_closedBall, dist_zero_right]
                          exact (norm_eigenvalue_le_norm _ hp.2).trans (hm.trans (le_max_left _ _))⟩
      obtain ⟨p₀, hp₀, hmax⟩ := hS_comp.exists_isMaxOn hS_ne
        (Complex.continuous_re.comp continuous_snd).continuousOn
      have hneg : p₀.2.re < 0 :=
        (hM.2.2.2 p₀.1 hp₀.1.1).2.2.2 p₀.2 (by rw [← DF_eigenvalues_eq hp₀.1.2]; exact hp₀.2)
      refine ⟨-p₀.2.re / 2, by linarith, fun i hi z hz => ?_⟩
      have hle : z.re ≤ p₀.2.re := hmax (show (i, z) ∈ S from ⟨hi, hz⟩)
      linarith
    obtain ⟨γ, hγpos, hγ⟩ := hD_gap
    have hcont_KB : ContinuousOn (fun i => KF ℓ i * BF ℓ i) (stratum K ℓ) :=
      continuousOn_rect_mul (continuousOn_KF hM ℓ) (continuousOn_BF hM ℓ)
    obtain ⟨CD, δ₁, hCD, hδ₁, hCD_bd⟩ :=
      uniform_exp_bound_perturbed_of_compact hcomp (continuousOn_DF hM ℓ) hcont_KB hγ
    obtain ⟨RB, hRB⟩ := (hcomp.image_of_continuousOn (continuousOn_BF hM ℓ)).isBounded.subset_closedBall (0 : Rect ℓ.val (d - ℓ.val))
    obtain ⟨RKM, hRKM⟩ := (hcomp.image_of_continuousOn (continuousOn_rect_mul (continuousOn_KF hM ℓ) (continuousOn_MF hM ℓ))).isBounded.subset_closedBall (0 : Rect (d - ℓ.val) ℓ.val)
    have hcont_T : ContinuousOn (TF ℓ) (stratum K ℓ) := by
      unfold TF; refine continuousOn_rect_mul ?_ (continuousOn_P ℓ); unfold blockMat
      exact (((continuousOn_const.add continuousOn_const).add
        (continuousOn_rect_mul (continuousOn_rect_mul continuousOn_const (continuousOn_KF hM ℓ))
          continuousOn_const)).add continuousOn_const)
    have hcont_Tinv : ContinuousOn (TF_inv ℓ) (stratum K ℓ) := by
      unfold TF_inv; refine continuousOn_rect_mul (continuousOn_Pinv hM ℓ) ?_; unfold blockMat
      exact (((continuousOn_const.add continuousOn_const).add
        (continuousOn_rect_mul (continuousOn_rect_mul continuousOn_const (continuousOn_KF hM ℓ).neg)
          continuousOn_const)).add continuousOn_const)
    obtain ⟨RT, hRT⟩ := (hcomp.image_of_continuousOn hcont_T).isBounded.subset_closedBall (0 : Mat d)
    obtain ⟨RTi, hRTi⟩ := (hcomp.image_of_continuousOn hcont_Tinv).isBounded.subset_closedBall (0 : Mat d)
    let MB := max RB 1
    let MKM := max RKM 1
    let MT := max RT 1
    let MTi := max RTi 1
    let C_loop := CM * MB * CD * MKM * (1 / (r - r')) * (2 / γ)
    let δ := min δ₁ (min (γ / (2 * (|r| + 1))) (min 1 (1 / (2 * (C_loop + 1)))))
    have hδpos : 0 < δ := by positivity
    let C_x := 2 * (CM + CM * MB * CD * (2 / γ))
    let C_dx := CM * MB * CD * (2 / γ) + C_loop * C_x
    let C_z := CD + CD * MKM * (2 / γ) * C_x
    let C_slow := MTi * (C_dx + C_z) * MT
    let C_exp := MTi * (C_x + 2 * C_z) * MT
    refine ⟨C_exp, C_slow, γ, δ, by positivity, by positivity, hγpos, hδpos,
      fun ε hε0 hεδ i hi => ?_⟩
    have hε1 : ε ≤ δ₁ := (hεδ.trans_le (min_le_left _ _)).le
    have hε_gam : ε ≤ γ / (2 * (|r| + 1)) :=
      (hεδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    have hε_le1 : ε ≤ 1 :=
      (hεδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le
    have hε_loop : ε * C_loop ≤ 1 / 2 := by
      have h1 : ε < 1 / (2 * (C_loop + 1)) :=
        hεδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h2 := mul_lt_mul_of_pos_right h1 (by positivity : 0 < 2 * (C_loop + 1))
      rw [one_div_mul_cancel (by positivity)] at h2
      nlinarith
    have hMB_i : ‖BF ℓ i‖ ≤ MB := by
      have hm := hRB ⟨i, hi, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hm.trans (le_max_left _ _)
    have hMKM_i : ‖KF ℓ i * MF ℓ i‖ ≤ MKM := by
      have hm := hRKM ⟨i, hi, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hm.trans (le_max_left _ _)
    have hMT_i : ‖TF ℓ i‖ ≤ MT := by
      have hm := hRT ⟨i, hi, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hm.trans (le_max_left _ _)
    have hMTi_i : ‖TF_inv ℓ i‖ ≤ MTi := by
      have hm := hRTi ⟨i, hi, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hm.trans (le_max_left _ _)
    have hgam_half : -γ / ε - r ≤ -γ / (2 * ε) := by
      have h1 : -r ≤ |r| + 1 := by linarith [neg_le_abs r]
      have h2 : ε * (|r| + 1) ≤ γ / 2 := by
        have := mul_le_mul_of_nonneg_right hε_gam (by positivity : 0 ≤ 2 * (|r| + 1))
        rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
      have h3 : -γ / ε - r = -(γ + r * ε) / ε := by field_simp [hε0.ne']; ring
      rw [h3, div_le_div_iff₀ hε0 (by positivity : 0 < 2 * ε)]
      have hre : -r * ε ≤ (|r| + 1) * ε := mul_le_mul_of_nonneg_right h1 hε0.le
      nlinarith [hε0]
    let Dε : Mat (d - ℓ.val) := ε⁻¹ • DF ℓ i + KF ℓ i * BF ℓ i
    let H0 : Mat d := blockMat ℓ (MF ℓ i) 0 0 Dε
    let H1 : Mat d := blockMat ℓ 0 (BF ℓ i) (KF ℓ i * MF ℓ i) 0
    have heq_phys : TF ℓ i * physical ε i * TF_inv ℓ i = H0 + H1 := by
      rw [physical, ← FF_eq_F hi.2, ← GF_eq_G hi.2, mul_add, add_mul,
        show TF ℓ i * (ε⁻¹ • FF ℓ i) * TF_inv ℓ i = ε⁻¹ • (TF ℓ i * FF ℓ i * TF_inv ℓ i) by
          simp [mul_smul_comm, smul_mul_assoc],
        conj_FF_eq hM ℓ hi, conj_GF_eq hM ℓ hi, blockMat_smul, blockMat_add]
      simp only [H0, H1, Dε, blockMat_add, smul_zero, zero_add, add_zero]
    have hDε_bd : ∀ s : ℝ, 0 ≤ s → ‖exp (s • Dε)‖ ≤ CD * Real.exp (-γ / ε * s) := by
      intro s hs
      have heq : s • Dε = (s / ε) • (DF ℓ i + ε • (KF ℓ i * BF ℓ i)) := by
        simp only [Dε, smul_add, smul_smul]
        have h1 : s * ε⁻¹ = s / ε := by ring
        have h2 : s / ε * ε = s := div_mul_cancel₀ s hε0.ne'
        rw [h1, h2]
      rw [heq]
      have := hCD_bd i hi ε hε0.le hε1 (s / ε) (div_nonneg hs hε0.le)
      have harg : -γ * (s / ε) = -γ / ε * s := by ring
      rwa [harg] at this
    have hint_slow : ∀ t : ℝ, 0 ≤ t →
        ∫ u in (0 : ℝ)..t, Real.exp ((r' - r) * (t - u)) ≤ 1 / (r - r') := by
      intro t _
      have hpos : 0 < r - r' := sub_pos.mpr hr'r
      have hftc : ∫ u in (0 : ℝ)..t, Real.exp (-(r - r') * (t - u)) =
          (1 - Real.exp (-(r - r') * t)) / (r - r') := by
        have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
            HasDerivAt (fun v => Real.exp (-(r - r') * (t - v)) / (r - r'))
              (Real.exp (-(r - r') * (t - u))) u := fun u _ => by
          have h1 : HasDerivAt (fun v : ℝ => -(r - r') * (t - v)) (r - r') u := by
            have hd' := ((hasDerivAt_id u).const_sub t).const_mul (-(r - r'))
            rw [show -(r - r') * -1 = r - r' by ring] at hd'
            exact hd'
          have h2 := (Real.hasDerivAt_exp _).comp u h1
          have h3 := h2.div_const (r - r')
          exact h3.congr_deriv (by rw [mul_div_cancel_right₀ _ hpos.ne'])
        have hint : IntervalIntegrable (fun u => Real.exp (-(r - r') * (t - u))) volume 0 t :=
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 t
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        simp [sub_div]
      rw [show (fun u => Real.exp ((r' - r) * (t - u))) =
          (fun u => Real.exp (-(r - r') * (t - u))) by ext u; congr 1; ring, hftc]
      rw [div_le_div_iff₀ hpos hpos]
      nlinarith [Real.exp_pos (-(r - r') * t)]
    have hint_fast : ∀ t : ℝ, 0 ≤ t →
        ∫ u in (0 : ℝ)..t, Real.exp (-γ / (2 * ε) * u) ≤ 2 * ε / γ := by
      intro t _
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun v => -(2 * ε / γ) * Real.exp (-(γ / (2 * ε)) * v))
            (Real.exp (-(γ / (2 * ε)) * u)) u := fun u _ => by
        have h1 : HasDerivAt (fun v : ℝ => -(γ / (2 * ε)) * v) (-(γ / (2 * ε))) u := by
          have hd' := (hasDerivAt_id u).const_mul (-(γ / (2 * ε)))
          rw [mul_one] at hd'
          exact hd'
        have h2 := ((Real.hasDerivAt_exp _).comp u h1).const_mul (-(2 * ε / γ))
        exact h2.congr_deriv (by field_simp [hε0.ne', hγpos.ne'])
      have hint : IntervalIntegrable (fun u => Real.exp (-(γ / (2 * ε)) * u)) volume 0 t :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
      have heq : (fun u => Real.exp (-γ / (2 * ε) * u)) =
          (fun u => Real.exp (-(γ / (2 * ε)) * u)) := by ext u; congr 1; ring
      rw [heq, hftc]
      simp only [mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
      have : 0 < 2 * ε / γ * Real.exp (-(γ / (2 * ε)) * t) := by positivity
      linarith
    have hint_fast_rev : ∀ t : ℝ, 0 ≤ t →
        ∫ u in (0 : ℝ)..t, Real.exp (-γ / (2 * ε) * (t - u)) ≤ 2 * ε / γ := by
      intro t ht
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun s => Real.exp (-γ / (2 * ε) * s)) t (a := 0) (b := t)
      simp only [sub_self, sub_zero] at hsub
      rw [hsub]
      exact hint_fast t ht
    let E : ℝ → Mat d := fun t => exp (t • (H0 + H1))
    have hcontE : Continuous E := continuous_mat_exp_smul (H0 + H1)
    have hduh : ∀ t : ℝ, E t - blockMat ℓ (exp (t • MF ℓ i)) 0 0 (exp (t • Dε)) =
        ∫ u in (0 : ℝ)..t, exp ((t - u) • H0) * H1 * E u := by
      intro t
      have h := duhamel_left H0 H1 t
      have hexp0 : exp (t • H0) = blockMat ℓ (exp (t • MF ℓ i)) 0 0 (exp (t • Dε)) := by
        simp only [H0, blockMat_smul, smul_zero, blockMat_exp_diag]
      rwa [← hexp0]
    -- Vector-level coupled Duhamel estimate for any T ≥ 0 and v ∈ ℝ^d
    have hvec_est : ∀ (T : ℝ), 0 ≤ T → ∀ v : EuclideanSpace ℝ (Fin d),
        let x : ℝ → EuclideanSpace ℝ (Fin ℓ.val) :=
          fun t => WithLp.toLp 2 (slowRowsF ℓ *ᵥ (E t *ᵥ v.ofLp))
        let z : ℝ → EuclideanSpace ℝ (Fin (d - ℓ.val)) :=
          fun t => WithLp.toLp 2 (fastRowsF ℓ *ᵥ (E t *ᵥ v.ofLp))
        let x₀ : EuclideanSpace ℝ (Fin ℓ.val) := WithLp.toLp 2 (slowRowsF ℓ *ᵥ v.ofLp)
        let z₀ : EuclideanSpace ℝ (Fin (d - ℓ.val)) := WithLp.toLp 2 (fastRowsF ℓ *ᵥ v.ofLp)
        Real.exp (-r * T) * ‖x T‖ ≤ C_x * ‖v‖ ∧
        Real.exp (-r * T) * ‖x T - WithLp.toLp 2 (exp (T • MF ℓ i) *ᵥ x₀.ofLp)‖ ≤
          C_dx * ε * ‖v‖ ∧
        Real.exp (-r * T) * ‖z T‖ ≤ C_z * (Real.exp (-γ * T / (2 * ε)) + ε) * ‖v‖ := by
      intro T hT v x z x₀ z₀
      have hx₀_le : ‖x₀‖ ≤ ‖v‖ := by
        have := (Matrix.toEuclideanLin (𝕜 := ℝ) (slowRowsF ℓ)).toContinuousLinearMap.le_opNorm v
        have hn : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (slowRowsF ℓ)).toContinuousLinearMap‖ ≤ 1 :=
          norm_slowRowsF_le ℓ
        exact this.trans (by nlinarith [norm_nonneg v])
      have hz₀_le : ‖z₀‖ ≤ ‖v‖ := by
        have := (Matrix.toEuclideanLin (𝕜 := ℝ) (fastRowsF ℓ)).toContinuousLinearMap.le_opNorm v
        have hn : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (fastRowsF ℓ)).toContinuousLinearMap‖ ≤ 1 :=
          norm_fastRowsF_le ℓ
        exact this.trans (by nlinarith [norm_nonneg v])
      have hcont_x : Continuous x := by
        let Lx : Mat d →L[ℝ] EuclideanSpace ℝ (Fin ℓ.val) :=
          ({ toFun := fun A => WithLp.toLp 2 (slowRowsF ℓ *ᵥ (A *ᵥ v.ofLp))
             map_add' := fun A B => by ext j; simp [Matrix.add_mulVec, Matrix.mulVec_add]
             map_smul' := fun c A => by ext j; simp [Matrix.smul_mulVec, Matrix.mulVec_smul] } :
            Mat d →ₗ[ℝ] EuclideanSpace ℝ (Fin ℓ.val)).toContinuousLinearMap
        exact Lx.continuous.comp hcontE
      have hcont_z : Continuous z := by
        let Lz : Mat d →L[ℝ] EuclideanSpace ℝ (Fin (d - ℓ.val)) :=
          ({ toFun := fun A => WithLp.toLp 2 (fastRowsF ℓ *ᵥ (A *ᵥ v.ofLp))
             map_add' := fun A B => by ext j; simp [Matrix.add_mulVec, Matrix.mulVec_add]
             map_smul' := fun c A => by ext j; simp [Matrix.smul_mulVec, Matrix.mulVec_smul] } :
            Mat d →ₗ[ℝ] EuclideanSpace ℝ (Fin (d - ℓ.val))).toContinuousLinearMap
        exact Lz.continuous.comp hcontE
      -- Project Duhamel formula to slow and fast components
      have hx_duh : ∀ t : ℝ, x t - WithLp.toLp 2 (exp (t • MF ℓ i) *ᵥ x₀.ofLp) =
          ∫ u in (0 : ℝ)..t, WithLp.toLp 2 (exp ((t - u) • MF ℓ i) *ᵥ (BF ℓ i *ᵥ (z u).ofLp)) := by
        intro t
        let Lx : Mat d →L[ℝ] EuclideanSpace ℝ (Fin ℓ.val) :=
          ({ toFun := fun A => WithLp.toLp 2 (slowRowsF ℓ *ᵥ (A *ᵥ v.ofLp))
             map_add' := fun A B => by ext j; simp [Matrix.add_mulVec, Matrix.mulVec_add]
             map_smul' := fun c A => by ext j; simp [Matrix.smul_mulVec, Matrix.mulVec_smul] } :
            Mat d →ₗ[ℝ] EuclideanSpace ℝ (Fin ℓ.val)).toContinuousLinearMap
        have hint : IntervalIntegrable (fun u => exp ((t - u) • H0) * H1 * E u) volume 0 t :=
          ((((continuous_mat_exp_smul H0).comp (continuous_const.sub continuous_id)).mul
            continuous_const).mul hcontE).intervalIntegrable 0 t
        have hmap := congrArg Lx (hduh t)
        have hcomm := Lx.intervalIntegral_comp_comm hint
        have hlhs : Lx (E t - blockMat ℓ (exp (t • MF ℓ i)) 0 0 (exp (t • Dε))) =
            x t - WithLp.toLp 2 (exp (t • MF ℓ i) *ᵥ x₀.ofLp) := by
          ext j
          change (slowRowsF ℓ *ᵥ ((E t - blockMat ℓ (exp (t • MF ℓ i)) 0 0 (exp (t • Dε))) *ᵥ v.ofLp)) j =
            (slowRowsF ℓ *ᵥ (E t *ᵥ v.ofLp)) j - (exp (t • MF ℓ i) *ᵥ (slowRowsF ℓ *ᵥ v.ofLp)) j
          rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Pi.sub_apply,
            Matrix.mulVec_mulVec v.ofLp (slowRowsF ℓ) (blockMat _ _ _ _ _),
            slowRowsF_mul_blockMat, Matrix.zero_mul, add_zero,
            ← Matrix.mulVec_mulVec]
        rw [hlhs, ← hcomm] at hmap
        rw [hmap]
        refine intervalIntegral.integral_congr fun u _ => ?_
        ext j
        have hexp_tu : exp ((t - u) • H0) =
            blockMat ℓ (exp ((t - u) • MF ℓ i)) 0 0 (exp ((t - u) • Dε)) := by
          simp only [H0, blockMat_smul, smul_zero, blockMat_exp_diag]
        simp only [Lx, z, hexp_tu, H1, blockMat_mul, Matrix.mul_zero, Matrix.zero_mul,
          add_zero, zero_add]
        change (slowRowsF ℓ *ᵥ ((blockMat ℓ 0 (exp ((t - u) • MF ℓ i) * BF ℓ i)
            (exp ((t - u) • Dε) * (KF ℓ i * MF ℓ i)) 0 * E u) *ᵥ v.ofLp)) j =
          (exp ((t - u) • MF ℓ i) *ᵥ (BF ℓ i *ᵥ (fastRowsF ℓ *ᵥ (E u *ᵥ v.ofLp)))) j
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, slowRowsF_mul_blockMat,
          Matrix.zero_mul, zero_add]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hz_duh : ∀ t : ℝ, z t - WithLp.toLp 2 (exp (t • Dε) *ᵥ z₀.ofLp) =
          ∫ u in (0 : ℝ)..t,
            WithLp.toLp 2 (exp ((t - u) • Dε) *ᵥ ((KF ℓ i * MF ℓ i) *ᵥ (x u).ofLp)) := by
        intro t
        let Lz : Mat d →L[ℝ] EuclideanSpace ℝ (Fin (d - ℓ.val)) :=
          ({ toFun := fun A => WithLp.toLp 2 (fastRowsF ℓ *ᵥ (A *ᵥ v.ofLp))
             map_add' := fun A B => by ext j; simp [Matrix.add_mulVec, Matrix.mulVec_add]
             map_smul' := fun c A => by ext j; simp [Matrix.smul_mulVec, Matrix.mulVec_smul] } :
            Mat d →ₗ[ℝ] EuclideanSpace ℝ (Fin (d - ℓ.val))).toContinuousLinearMap
        have hint : IntervalIntegrable (fun u => exp ((t - u) • H0) * H1 * E u) volume 0 t :=
          ((((continuous_mat_exp_smul H0).comp (continuous_const.sub continuous_id)).mul
            continuous_const).mul hcontE).intervalIntegrable 0 t
        have hmap := congrArg Lz (hduh t)
        have hcomm := Lz.intervalIntegral_comp_comm hint
        have hlhs : Lz (E t - blockMat ℓ (exp (t • MF ℓ i)) 0 0 (exp (t • Dε))) =
            z t - WithLp.toLp 2 (exp (t • Dε) *ᵥ z₀.ofLp) := by
          ext j
          change (fastRowsF ℓ *ᵥ ((E t - blockMat ℓ (exp (t • MF ℓ i)) 0 0 (exp (t • Dε))) *ᵥ v.ofLp)) j =
            (fastRowsF ℓ *ᵥ (E t *ᵥ v.ofLp)) j - (exp (t • Dε) *ᵥ (fastRowsF ℓ *ᵥ v.ofLp)) j
          rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Pi.sub_apply,
            Matrix.mulVec_mulVec v.ofLp (fastRowsF ℓ) (blockMat _ _ _ _ _),
            fastRowsF_mul_blockMat, Matrix.zero_mul, zero_add,
            ← Matrix.mulVec_mulVec]
        rw [hlhs, ← hcomm] at hmap
        rw [hmap]
        refine intervalIntegral.integral_congr fun u _ => ?_
        have hexp_tu : exp ((t - u) • H0) =
            blockMat ℓ (exp ((t - u) • MF ℓ i)) 0 0 (exp ((t - u) • Dε)) := by
          simp only [H0, blockMat_smul, smul_zero, blockMat_exp_diag]
        ext j
        simp only [Lz, x, hexp_tu, H1, blockMat_mul, Matrix.mul_zero, Matrix.zero_mul,
          add_zero, zero_add]
        change (fastRowsF ℓ *ᵥ ((blockMat ℓ 0 (exp ((t - u) • MF ℓ i) * BF ℓ i)
            (exp ((t - u) • Dε) * (KF ℓ i * MF ℓ i)) 0 * E u) *ᵥ v.ofLp)) j =
          (exp ((t - u) • Dε) *ᵥ ((KF ℓ i * MF ℓ i) *ᵥ (slowRowsF ℓ *ᵥ (E u *ᵥ v.ofLp)))) j
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, fastRowsF_mul_blockMat,
          Matrix.zero_mul, add_zero]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      -- Bound weighted supremum X_T on [0, T]
      let wx : ℝ → ℝ := fun t => Real.exp (-r * t) * ‖x t‖
      have hwx_cont : Continuous wx :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont_x.norm
      let XT : ℝ := sSup (wx '' Set.Icc 0 T)
      have hXT_ne : (wx '' Set.Icc 0 T).Nonempty := ⟨wx 0, 0, ⟨le_rfl, hT⟩, rfl⟩
      have hXT_bdd : BddAbove (wx '' Set.Icc 0 T) := (isCompact_Icc.image hwx_cont).bddAbove
      have hXT_nn : 0 ≤ XT :=
        le_trans (by positivity : 0 ≤ wx 0) (le_csSup hXT_bdd ⟨0, ⟨le_rfl, hT⟩, rfl⟩)
      have hx_le_XT : ∀ u ∈ Set.Icc 0 T, ‖x u‖ ≤ XT * Real.exp (r * u) := fun u hu => by
        have h := le_csSup hXT_bdd ⟨u, hu, rfl⟩
        calc ‖x u‖ = Real.exp (r * u) * wx u := by
              simp only [wx, ← mul_assoc, ← Real.exp_add]; simp
          _ ≤ Real.exp (r * u) * XT := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
          _ = XT * Real.exp (r * u) := mul_comm _ _
      -- Bound weighted z(t) on [0, T]
      have hz_bd : ∀ t ∈ Set.Icc 0 T,
          Real.exp (-r * t) * ‖z t‖ ≤
            CD * Real.exp (-γ * t / (2 * ε)) * ‖v‖ + (CD * MKM * (2 / γ)) * ε * XT := by
        intro t ht
        have h1 : ‖z t‖ ≤ ‖WithLp.toLp 2 (exp (t • Dε) *ᵥ z₀.ofLp)‖ +
            ‖∫ u in (0 : ℝ)..t, WithLp.toLp 2 (exp ((t - u) • Dε) *ᵥ ((KF ℓ i * MF ℓ i) *ᵥ (x u).ofLp))‖ := by
          have := norm_add_le (WithLp.toLp 2 (exp (t • Dε) *ᵥ z₀.ofLp))
            (z t - WithLp.toLp 2 (exp (t • Dε) *ᵥ z₀.ofLp))
          rw [add_sub_cancel, hz_duh t] at this; exact this
        have hinit : Real.exp (-r * t) * ‖WithLp.toLp 2 (exp (t • Dε) *ᵥ z₀.ofLp)‖ ≤
            CD * Real.exp (-γ * t / (2 * ε)) * ‖v‖ := by
          calc Real.exp (-r * t) * ‖WithLp.toLp 2 (exp (t • Dε) *ᵥ z₀.ofLp)‖
              ≤ Real.exp (-r * t) * (‖exp (t • Dε)‖ * ‖z₀‖) := by
                gcongr; exact (toCLM (exp (t • Dε))).le_opNorm z₀
            _ ≤ Real.exp (-r * t) * ((CD * Real.exp (-γ / ε * t)) * ‖v‖) := by
                gcongr; exact hDε_bd t ht.1
            _ = CD * Real.exp ((-γ / ε - r) * t) * ‖v‖ := by
                rw [show (-γ / ε - r) * t = -r * t + -γ / ε * t by ring, Real.exp_add]; ring
            _ ≤ CD * Real.exp (-γ * t / (2 * ε)) * ‖v‖ := by
                gcongr
                rw [show -γ * t / (2 * ε) = (-γ / (2 * ε)) * t by ring]
                exact mul_le_mul_of_nonneg_right hgam_half ht.1
        have hint_bd : Real.exp (-r * t) *
            ‖∫ u in (0 : ℝ)..t, WithLp.toLp 2 (exp ((t - u) • Dε) *ᵥ ((KF ℓ i * MF ℓ i) *ᵥ (x u).ofLp))‖ ≤
            (CD * MKM * (2 / γ)) * ε * XT := by
          have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) ht.1
            (f := fun u => WithLp.toLp 2 (exp ((t - u) • Dε) *ᵥ ((KF ℓ i * MF ℓ i) *ᵥ (x u).ofLp)))
          have hmono : ∫ u in (0 : ℝ)..t,
              ‖WithLp.toLp 2 (exp ((t - u) • Dε) *ᵥ ((KF ℓ i * MF ℓ i) *ᵥ (x u).ofLp))‖ ≤
              ∫ u in (0 : ℝ)..t, (CD * MKM * XT * Real.exp (r * t)) *
                Real.exp (-γ / (2 * ε) * (t - u)) := by
            refine intervalIntegral.integral_mono_on ht.1 ?_ ?_ fun u hu => ?_
            · have hc : Continuous (fun u : ℝ =>
                  WithLp.toLp 2 (exp ((t - u) • Dε) *ᵥ ((KF ℓ i * MF ℓ i) *ᵥ (x u).ofLp))) := by
                have hc1 : Continuous (fun u : ℝ => toCLM (exp ((t - u) • Dε))) :=
                  toCLM_continuous.comp ((continuous_mat_exp_smul Dε).comp (continuous_const.sub continuous_id))
                have hc2 : Continuous (fun u : ℝ =>
                    ((Matrix.toEuclideanLin (𝕜 := ℝ) (KF ℓ i * MF ℓ i)).toContinuousLinearMap) (x u)) :=
                  (Matrix.toEuclideanLin (𝕜 := ℝ) (KF ℓ i * MF ℓ i)).toContinuousLinearMap.continuous.comp hcont_x
                exact hc1.clm_apply hc2
              exact hc.norm.intervalIntegrable 0 t
            · exact (Real.continuous_exp.comp
                (continuous_const.mul (continuous_const.sub continuous_id))).const_mul _ |>.intervalIntegrable 0 t
            · calc ‖WithLp.toLp 2 (exp ((t - u) • Dε) *ᵥ ((KF ℓ i * MF ℓ i) *ᵥ (x u).ofLp))‖
                  ≤ ‖exp ((t - u) • Dε)‖ * ‖KF ℓ i * MF ℓ i‖ * ‖x u‖ := by
                    calc _ ≤ ‖toCLM (exp ((t - u) • Dε))‖ *
                              ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (KF ℓ i * MF ℓ i)).toContinuousLinearMap (x u)‖ :=
                            (toCLM _).le_opNorm _
                      _ ≤ ‖exp ((t - u) • Dε)‖ * (‖KF ℓ i * MF ℓ i‖ * ‖x u‖) := by
                            rw [norm_toCLM]
                            exact mul_le_mul_of_nonneg_left
                              ((Matrix.toEuclideanLin (𝕜 := ℝ) (KF ℓ i * MF ℓ i)).toContinuousLinearMap.le_opNorm _)
                              (norm_nonneg _)
                      _ = _ := by ring
                _ ≤ (CD * Real.exp (-γ / ε * (t - u))) * MKM * (XT * Real.exp (r * u)) := by
                    gcongr
                    · exact hDε_bd (t - u) (sub_nonneg.mpr hu.2)
                    · exact hx_le_XT u ⟨hu.1, hu.2.trans ht.2⟩
                _ = (CD * MKM * XT * Real.exp (r * t)) * Real.exp ((-γ / ε - r) * (t - u)) := by
                    have harg : -γ / ε * (t - u) + r * u = r * t + (-γ / ε - r) * (t - u) := by ring
                    calc (CD * Real.exp (-γ / ε * (t - u))) * MKM * (XT * Real.exp (r * u))
                        = CD * MKM * XT * (Real.exp (-γ / ε * (t - u)) * Real.exp (r * u)) := by ring
                      _ = CD * MKM * XT * (Real.exp (r * t + (-γ / ε - r) * (t - u))) := by
                          rw [← Real.exp_add, harg]
                      _ = _ := by rw [Real.exp_add]; ring
                _ ≤ (CD * MKM * XT * Real.exp (r * t)) * Real.exp (-γ / (2 * ε) * (t - u)) := by
                    exact mul_le_mul_of_nonneg_left
                      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hgam_half (sub_nonneg.mpr hu.2)))
                      (by positivity)
          rw [intervalIntegral.integral_const_mul] at hmono
          calc Real.exp (-r * t) * _
              ≤ Real.exp (-r * t) * ((CD * MKM * XT * Real.exp (r * t)) *
                  ∫ u in (0 : ℝ)..t, Real.exp (-γ / (2 * ε) * (t - u))) := by
                gcongr; exact hnorm.trans hmono
            _ = (CD * MKM * XT) * ∫ u in (0 : ℝ)..t, Real.exp (-γ / (2 * ε) * (t - u)) := by
                have hcancel : Real.exp (-r * t) * Real.exp (r * t) = 1 := by
                  rw [← Real.exp_add]; simp
                calc _ = (Real.exp (-r * t) * Real.exp (r * t)) *
                          ((CD * MKM * XT) * ∫ u in (0 : ℝ)..t, Real.exp (-γ / (2 * ε) * (t - u))) := by ring
                  _ = _ := by rw [hcancel, one_mul]
            _ ≤ (CD * MKM * XT) * (2 * ε / γ) := by gcongr; exact hint_fast_rev t ht.1
            _ = (CD * MKM * (2 / γ)) * ε * XT := by ring
        have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-r * t)).le
        rw [mul_add] at this
        linarith
      -- Bound weighted x(t) - exp(t M) x0 on [0, T]
      have hdx_bd : ∀ t ∈ Set.Icc 0 T,
          Real.exp (-r * t) * ‖x t - WithLp.toLp 2 (exp (t • MF ℓ i) *ᵥ x₀.ofLp)‖ ≤
            (CM * MB * CD * (2 / γ)) * ε * ‖v‖ + C_loop * ε * XT := by
        intro t ht
        rw [hx_duh t]
        have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) ht.1
          (f := fun u => WithLp.toLp 2 (exp ((t - u) • MF ℓ i) *ᵥ (BF ℓ i *ᵥ (z u).ofLp)))
        have hmono : ∫ u in (0 : ℝ)..t,
            ‖WithLp.toLp 2 (exp ((t - u) • MF ℓ i) *ᵥ (BF ℓ i *ᵥ (z u).ofLp))‖ ≤
            ∫ u in (0 : ℝ)..t,
              Real.exp (r * t) *
                ((CM * MB * CD * ‖v‖) * Real.exp (-γ / (2 * ε) * u) +
                 (CM * MB * CD * MKM * (2 / γ) * ε * XT) * Real.exp ((r' - r) * (t - u))) := by
          refine intervalIntegral.integral_mono_on ht.1 ?_ ?_ fun u hu => ?_
          · have hc : Continuous (fun u : ℝ =>
                WithLp.toLp 2 (exp ((t - u) • MF ℓ i) *ᵥ (BF ℓ i *ᵥ (z u).ofLp))) := by
              have hc1 : Continuous (fun u : ℝ => toCLM (exp ((t - u) • MF ℓ i))) :=
                toCLM_continuous.comp ((continuous_mat_exp_smul (MF ℓ i)).comp (continuous_const.sub continuous_id))
              have hc2 : Continuous (fun u : ℝ =>
                  (Matrix.toEuclideanLin (𝕜 := ℝ) (BF ℓ i)).toContinuousLinearMap (z u)) :=
                (Matrix.toEuclideanLin (𝕜 := ℝ) (BF ℓ i)).toContinuousLinearMap.continuous.comp hcont_z
              exact hc1.clm_apply hc2
            exact hc.norm.intervalIntegrable 0 t
          · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _ |>.add
              ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).const_mul _)).const_mul _
              |>.intervalIntegrable 0 t
          · have hz_u := hz_bd u ⟨hu.1, hu.2.trans ht.2⟩
            have hzu : ‖z u‖ ≤ Real.exp (r * u) *
                (CD * Real.exp (-γ * u / (2 * ε)) * ‖v‖ + (CD * MKM * (2 / γ)) * ε * XT) := by
              have hcancel : Real.exp (r * u) * Real.exp (-r * u) = 1 := by
                rw [← Real.exp_add]; simp
              calc ‖z u‖ = Real.exp (r * u) * (Real.exp (-r * u) * ‖z u‖) := by
                    rw [← mul_assoc, hcancel, one_mul]
                _ ≤ _ := mul_le_mul_of_nonneg_left hz_u (Real.exp_pos _).le
            have htu_nn : 0 ≤ t - u := sub_nonneg.mpr hu.2
            have he_le1 : Real.exp ((r' - r) * (t - u)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith)
            have hcombine : Real.exp (r' * (t - u)) * Real.exp (r * u) =
                Real.exp (r * t) * Real.exp ((r' - r) * (t - u)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc ‖WithLp.toLp 2 (exp ((t - u) • MF ℓ i) *ᵥ (BF ℓ i *ᵥ (z u).ofLp))‖
                ≤ ‖exp ((t - u) • MF ℓ i)‖ * ‖BF ℓ i‖ * ‖z u‖ := by
                  calc _ ≤ ‖toCLM (exp ((t - u) • MF ℓ i))‖ *
                            ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (BF ℓ i)).toContinuousLinearMap (z u)‖ :=
                          (toCLM _).le_opNorm _
                    _ ≤ ‖exp ((t - u) • MF ℓ i)‖ * (‖BF ℓ i‖ * ‖z u‖) := by
                          rw [norm_toCLM]
                          exact mul_le_mul_of_nonneg_left
                            ((Matrix.toEuclideanLin (𝕜 := ℝ) (BF ℓ i)).toContinuousLinearMap.le_opNorm _)
                            (norm_nonneg _)
                    _ = _ := by ring
              _ ≤ (CM * Real.exp (r' * (t - u))) * MB *
                    (Real.exp (r * u) * (CD * Real.exp (-γ * u / (2 * ε)) * ‖v‖ +
                      (CD * MKM * (2 / γ)) * ε * XT)) := by
                  gcongr; exact hCM_bd i hi (t - u) htu_nn
              _ = Real.exp (r * t) * Real.exp ((r' - r) * (t - u)) *
                    ((CM * MB * CD * ‖v‖) * Real.exp (-γ * u / (2 * ε)) +
                     CM * MB * CD * MKM * (2 / γ) * ε * XT) := by
                  calc _ = CM * MB * (Real.exp (r' * (t - u)) * Real.exp (r * u)) *
                          (CD * Real.exp (-γ * u / (2 * ε)) * ‖v‖ +
                            (CD * MKM * (2 / γ)) * ε * XT) := by ring
                    _ = _ := by rw [hcombine]; ring
              _ ≤ Real.exp (r * t) *
                    ((CM * MB * CD * ‖v‖) * Real.exp (-γ / (2 * ε) * u) +
                     (CM * MB * CD * MKM * (2 / γ) * ε * XT) * Real.exp ((r' - r) * (t - u))) := by
                  rw [mul_assoc, mul_add]
                  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_comm _ _).le) (Real.exp_pos _).le
                  calc Real.exp ((r' - r) * (t - u)) * ((CM * MB * CD * ‖v‖) * Real.exp (-γ * u / (2 * ε)))
                      ≤ 1 * ((CM * MB * CD * ‖v‖) * Real.exp (-γ * u / (2 * ε))) :=
                        mul_le_mul_of_nonneg_right he_le1 (by positivity)
                    _ = (CM * MB * CD * ‖v‖) * Real.exp (-γ / (2 * ε) * u) := by
                        rw [one_mul]; congr 2; ring
        have hint1 : IntervalIntegrable
            (fun u : ℝ => (CM * MB * CD * ‖v‖) * Real.exp (-γ / (2 * ε) * u)) volume 0 t :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable 0 t
        have hint2 : IntervalIntegrable
            (fun u : ℝ => (CM * MB * CD * MKM * (2 / γ) * ε * XT) *
              Real.exp ((r' - r) * (t - u))) volume 0 t :=
          ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).const_mul _).intervalIntegrable 0 t
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
        have hcancel : Real.exp (-r * t) * Real.exp (r * t) = 1 := by
          rw [← Real.exp_add]; simp
        calc Real.exp (-r * t) * _
            ≤ Real.exp (-r * t) * (Real.exp (r * t) *
                ((CM * MB * CD * ‖v‖) * (∫ u in (0 : ℝ)..t, Real.exp (-γ / (2 * ε) * u)) +
                 (CM * MB * CD * MKM * (2 / γ) * ε * XT) *
                   (∫ u in (0 : ℝ)..t, Real.exp ((r' - r) * (t - u))))) := by
              gcongr; exact hnorm.trans hmono
          _ = (CM * MB * CD * ‖v‖) * (∫ u in (0 : ℝ)..t, Real.exp (-γ / (2 * ε) * u)) +
              (CM * MB * CD * MKM * (2 / γ) * ε * XT) *
                (∫ u in (0 : ℝ)..t, Real.exp ((r' - r) * (t - u))) := by
              rw [← mul_assoc, hcancel, one_mul]
          _ ≤ (CM * MB * CD * ‖v‖) * (2 * ε / γ) +
              (CM * MB * CD * MKM * (2 / γ) * ε * XT) * (1 / (r - r')) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (hint_fast t ht.1) (by positivity))
                (mul_le_mul_of_nonneg_left (hint_slow t ht.1) (by positivity))
          _ = (CM * MB * CD * (2 / γ)) * ε * ‖v‖ + C_loop * ε * XT := by
              simp only [C_loop]; ring
      -- Absorb C_loop * ε * XT into XT
      have hXT_step : XT ≤ (CM + CM * MB * CD * (2 / γ)) * ‖v‖ + (1 / 2) * XT := by
        refine csSup_le hXT_ne ?_
        rintro _ ⟨t, ht, rfl⟩
        have h1 : ‖x t‖ ≤ ‖WithLp.toLp 2 (exp (t • MF ℓ i) *ᵥ x₀.ofLp)‖ +
            ‖x t - WithLp.toLp 2 (exp (t • MF ℓ i) *ᵥ x₀.ofLp)‖ := by
          have := norm_add_le (WithLp.toLp 2 (exp (t • MF ℓ i) *ᵥ x₀.ofLp))
            (x t - WithLp.toLp 2 (exp (t • MF ℓ i) *ᵥ x₀.ofLp))
          rw [add_sub_cancel] at this; exact this
        have hinit_x : Real.exp (-r * t) * ‖WithLp.toLp 2 (exp (t • MF ℓ i) *ᵥ x₀.ofLp)‖ ≤ CM * ‖v‖ := by
          calc _ ≤ Real.exp (-r * t) * (‖exp (t • MF ℓ i)‖ * ‖x₀‖) := by
                gcongr; exact (toCLM _).le_opNorm x₀
            _ ≤ Real.exp (-r * t) * ((CM * Real.exp (r' * t)) * ‖v‖) := by
                gcongr; exact hCM_bd i hi t ht.1
            _ = CM * Real.exp ((r' - r) * t) * ‖v‖ := by
                rw [show (r' - r) * t = -r * t + r' * t by ring, Real.exp_add]; ring
            _ ≤ CM * 1 * ‖v‖ := by gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
            _ = CM * ‖v‖ := by ring
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-r * t)).le
        rw [mul_add] at hmul
        have hdx := hdx_bd t ht
        have hloop_le : C_loop * ε * XT ≤ (1 / 2) * XT := by
          have : C_loop * ε ≤ 1 / 2 := by linarith
          nlinarith
        have hε_term : (CM * MB * CD * (2 / γ)) * ε * ‖v‖ ≤ (CM * MB * CD * (2 / γ)) * ‖v‖ := by
          have hc : 0 ≤ CM * MB * CD * (2 / γ) * ‖v‖ := by positivity
          nlinarith [hε_le1]
        change Real.exp (-r * t) * ‖x t‖ ≤ _
        linarith
      have hXT_le : XT ≤ C_x * ‖v‖ := by simp only [C_x]; linarith
      refine ⟨(le_csSup hXT_bdd ⟨T, ⟨hT, le_rfl⟩, rfl⟩).trans hXT_le, ?_, ?_⟩
      · have hdxT := hdx_bd T ⟨hT, le_rfl⟩
        have h1 : C_loop * ε * XT ≤ C_loop * ε * (C_x * ‖v‖) := by gcongr
        calc Real.exp (-r * T) * ‖x T - WithLp.toLp 2 (exp (T • MF ℓ i) *ᵥ x₀.ofLp)‖
            ≤ (CM * MB * CD * (2 / γ)) * ε * ‖v‖ + C_loop * ε * (C_x * ‖v‖) := by linarith
          _ = C_dx * ε * ‖v‖ := by simp only [C_dx]; ring
      · have hzT := hz_bd T ⟨hT, le_rfl⟩
        have h1 : (CD * MKM * (2 / γ)) * ε * XT ≤ (CD * MKM * (2 / γ)) * ε * (C_x * ‖v‖) := by gcongr
        calc Real.exp (-r * T) * ‖z T‖
            ≤ CD * Real.exp (-γ * T / (2 * ε)) * ‖v‖ + (CD * MKM * (2 / γ)) * ε * (C_x * ‖v‖) := by linarith
          _ ≤ (CD + CD * MKM * (2 / γ) * C_x) * (Real.exp (-γ * T / (2 * ε)) + ε) * ‖v‖ := by
              have h1 : 0 ≤ CD * MKM * (2 / γ) * C_x * Real.exp (-γ * T / (2 * ε)) * ‖v‖ := by positivity
              have h2 : 0 ≤ CD * ε * ‖v‖ := by positivity
              linarith
    -- Convert vector bounds to operator norm bounds and conjugate back by T_i
    have hT_n : ‖TF ℓ i‖ ≤ MT := hMT_i
    have hTi_n : ‖TF_inv ℓ i‖ ≤ MTi := hMTi_i
    have hrecover_phys : ∀ t : ℝ, exp (t • physical ε i) = TF_inv ℓ i * E t * TF ℓ i := by
      intro t
      have hconj : TF ℓ i * exp (t • physical ε i) * TF_inv ℓ i = E t := by
        rw [exp_conj_TF hM ℓ hi,
          show TF ℓ i * (t • physical ε i) * TF_inv ℓ i = t • (TF ℓ i * physical ε i * TF_inv ℓ i) by
            simp, heq_phys]
      rw [← hconj, ← Matrix.mul_assoc (TF_inv ℓ i), ← Matrix.mul_assoc (TF_inv ℓ i),
        TF_inv_mul_TF hM ℓ hi, Matrix.one_mul, Matrix.mul_assoc, TF_inv_mul_TF hM ℓ hi, Matrix.mul_one]
    have hrecover_slow : ∀ t : ℝ, J i * exp (t • M i) * q i =
        TF_inv ℓ i * blockMat ℓ (exp (t • MF ℓ i)) 0 0 0 * TF ℓ i := by
      intro t
      have hconj : TF ℓ i * (JF ℓ i * exp (t • MF ℓ i) * qF ℓ i) * TF_inv ℓ i =
          blockMat ℓ (exp (t • MF ℓ i)) 0 0 0 := by
        calc TF ℓ i * (JF ℓ i * exp (t • MF ℓ i) * qF ℓ i) * TF_inv ℓ i
            = (TF ℓ i * JF ℓ i) * exp (t • MF ℓ i) * (qF ℓ i * TF_inv ℓ i) := by
              simp only [Matrix.mul_assoc]
          _ = (slowRowsF ℓ).transpose * exp (t • MF ℓ i) * slowRowsF ℓ := by
              rw [TF_mul_JF hM ℓ hi, qF_mul_TF_inv hM ℓ hi]
          _ = blockMat ℓ (exp (t • MF ℓ i)) 0 0 0 := by simp [blockMat]
      rw [J_exp_M_q_eq_F hi.2 t, ← hconj]
      calc JF ℓ i * exp (t • MF ℓ i) * qF ℓ i
          = (TF_inv ℓ i * TF ℓ i) * (JF ℓ i * exp (t • MF ℓ i) * qF ℓ i) * (TF_inv ℓ i * TF ℓ i) := by
            rw [TF_inv_mul_TF hM ℓ hi, Matrix.one_mul, Matrix.mul_one]
        _ = TF_inv ℓ i * (TF ℓ i * (JF ℓ i * exp (t • MF ℓ i) * qF ℓ i) * TF_inv ℓ i) * TF ℓ i := by
            simp only [Matrix.mul_assoc]
    have hsplit_norm : ∀ w : EuclideanSpace ℝ (Fin d),
        ‖w‖ ≤ ‖WithLp.toLp 2 (slowRowsF ℓ *ᵥ w.ofLp)‖ + ‖WithLp.toLp 2 (fastRowsF ℓ *ᵥ w.ofLp)‖ := by
      intro w
      have hw : w = WithLp.toLp 2 ((slowRowsF ℓ).transpose *ᵥ (slowRowsF ℓ *ᵥ w.ofLp)) +
          WithLp.toLp 2 ((fastRowsF ℓ).transpose *ᵥ (fastRowsF ℓ *ᵥ w.ofLp)) := by
        ext j
        have := congrFun (congrArg (fun M => M *ᵥ w.ofLp) (slow_add_fast_proj ℓ)) j
        simp only [Matrix.add_mulVec, Matrix.one_mulVec] at this
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at this
        exact this.symm
      let us : EuclideanSpace ℝ (Fin ℓ.val) := WithLp.toLp 2 (slowRowsF ℓ *ᵥ w.ofLp)
      let uf : EuclideanSpace ℝ (Fin (d - ℓ.val)) := WithLp.toLp 2 (fastRowsF ℓ *ᵥ w.ofLp)
      have hw : w = WithLp.toLp 2 ((slowRowsF ℓ).transpose *ᵥ us.ofLp) +
          WithLp.toLp 2 ((fastRowsF ℓ).transpose *ᵥ uf.ofLp) := by
        ext j
        have := congrFun (congrArg (fun M => M *ᵥ w.ofLp) (slow_add_fast_proj ℓ)) j
        simp only [Matrix.add_mulVec, Matrix.one_mulVec] at this
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at this
        exact this.symm
      have hs_le : ‖WithLp.toLp 2 ((slowRowsF ℓ).transpose *ᵥ us.ofLp)‖ ≤ ‖us‖ := by
        have h1 : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (slowRowsF ℓ).transpose).toContinuousLinearMap us‖ ≤
            ‖(slowRowsF ℓ).transpose‖ * ‖us‖ :=
          (Matrix.toEuclideanLin (𝕜 := ℝ) (slowRowsF ℓ).transpose).toContinuousLinearMap.le_opNorm us
        exact h1.trans (by nlinarith [norm_slowRowsF_transpose_le ℓ, norm_nonneg us])
      have hf_le : ‖WithLp.toLp 2 ((fastRowsF ℓ).transpose *ᵥ uf.ofLp)‖ ≤ ‖uf‖ := by
        have h1 : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (fastRowsF ℓ).transpose).toContinuousLinearMap uf‖ ≤
            ‖(fastRowsF ℓ).transpose‖ * ‖uf‖ :=
          (Matrix.toEuclideanLin (𝕜 := ℝ) (fastRowsF ℓ).transpose).toContinuousLinearMap.le_opNorm uf
        exact h1.trans (by nlinarith [norm_fastRowsF_transpose_le ℓ, norm_nonneg uf])
      calc ‖w‖ ≤ ‖WithLp.toLp 2 ((slowRowsF ℓ).transpose *ᵥ us.ofLp)‖ +
              ‖WithLp.toLp 2 ((fastRowsF ℓ).transpose *ᵥ uf.ofLp)‖ := by
            rw [hw]; exact norm_add_le _ _
        _ ≤ ‖us‖ + ‖uf‖ := add_le_add hs_le hf_le
    constructor
    · intro t ht
      have hEt : ‖E t‖ ≤ (C_x + 2 * C_z) * Real.exp (r * t) := by
        rw [← norm_toCLM]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        obtain ⟨hx_t, _, hz_t⟩ := hvec_est t ht v
        have hcancel : Real.exp (r * t) * Real.exp (-r * t) = 1 := by rw [← Real.exp_add]; simp
        have hx' : ‖WithLp.toLp 2 (slowRowsF ℓ *ᵥ (E t *ᵥ v.ofLp))‖ ≤ C_x * Real.exp (r * t) * ‖v‖ := by
          calc _ = Real.exp (r * t) * (Real.exp (-r * t) * ‖WithLp.toLp 2 (slowRowsF ℓ *ᵥ (E t *ᵥ v.ofLp))‖) := by
                rw [← mul_assoc, hcancel, one_mul]
            _ ≤ Real.exp (r * t) * (C_x * ‖v‖) := mul_le_mul_of_nonneg_left hx_t (Real.exp_pos _).le
            _ = _ := by ring
        have hz' : ‖WithLp.toLp 2 (fastRowsF ℓ *ᵥ (E t *ᵥ v.ofLp))‖ ≤ 2 * C_z * Real.exp (r * t) * ‖v‖ := by
          have hexp_le : Real.exp (-γ * t / (2 * ε)) + ε ≤ 2 := by
            have h1 : Real.exp (-γ * t / (2 * ε)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
            linarith
          calc _ = Real.exp (r * t) * (Real.exp (-r * t) * ‖WithLp.toLp 2 (fastRowsF ℓ *ᵥ (E t *ᵥ v.ofLp))‖) := by
                rw [← mul_assoc, hcancel, one_mul]
            _ ≤ Real.exp (r * t) * (C_z * (Real.exp (-γ * t / (2 * ε)) + ε) * ‖v‖) :=
                mul_le_mul_of_nonneg_left hz_t (Real.exp_pos _).le
            _ ≤ Real.exp (r * t) * (C_z * 2 * ‖v‖) := by gcongr
            _ = 2 * C_z * Real.exp (r * t) * ‖v‖ := by ring
        refine (hsplit_norm (toCLM (E t) v)).trans ?_
        change ‖WithLp.toLp 2 (slowRowsF ℓ *ᵥ (E t *ᵥ v.ofLp))‖ +
            ‖WithLp.toLp 2 (fastRowsF ℓ *ᵥ (E t *ᵥ v.ofLp))‖ ≤ _
        linarith
      rw [hrecover_phys t]
      calc ‖TF_inv ℓ i * E t * TF ℓ i‖
          ≤ ‖TF_inv ℓ i‖ * ‖E t‖ * ‖TF ℓ i‖ :=
            (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ MTi * ((C_x + 2 * C_z) * Real.exp (r * t)) * MT := by gcongr
        _ = C_exp * Real.exp (r * t) := by simp only [C_exp]; ring
    · intro t ht
      have hdiff : ‖E t - blockMat ℓ (exp (t • MF ℓ i)) 0 0 0‖ ≤
          (C_dx + C_z) * (Real.exp (-γ * t / (2 * ε)) + ε) * Real.exp (r * t) := by
        rw [← norm_toCLM]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        obtain ⟨_, hdx_t, hz_t⟩ := hvec_est t ht v
        have hcancel : Real.exp (r * t) * Real.exp (-r * t) = 1 := by rw [← Real.exp_add]; simp
        have hslow_eq : slowRowsF ℓ *ᵥ ((E t - blockMat ℓ (exp (t • MF ℓ i)) 0 0 0) *ᵥ v.ofLp) =
            slowRowsF ℓ *ᵥ (E t *ᵥ v.ofLp) - exp (t • MF ℓ i) *ᵥ (slowRowsF ℓ *ᵥ v.ofLp) := by
          simp [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, slowRowsF_mul_blockMat]
        have hfast_eq : fastRowsF ℓ *ᵥ ((E t - blockMat ℓ (exp (t • MF ℓ i)) 0 0 0) *ᵥ v.ofLp) =
            fastRowsF ℓ *ᵥ (E t *ᵥ v.ofLp) := by
          simp [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, fastRowsF_mul_blockMat]
        refine (hsplit_norm (toCLM (E t - blockMat ℓ (exp (t • MF ℓ i)) 0 0 0) v)).trans ?_
        rw [show (toCLM (E t - blockMat ℓ (exp (t • MF ℓ i)) 0 0 0) v).ofLp =
              (E t - blockMat ℓ (exp (t • MF ℓ i)) 0 0 0) *ᵥ v.ofLp from rfl,
            hslow_eq, hfast_eq]
        have h1 : ‖WithLp.toLp 2 (slowRowsF ℓ *ᵥ (E t *ᵥ v.ofLp) -
              exp (t • MF ℓ i) *ᵥ (slowRowsF ℓ *ᵥ v.ofLp))‖ ≤
            C_dx * (Real.exp (-γ * t / (2 * ε)) + ε) * Real.exp (r * t) * ‖v‖ := by
          calc _ = Real.exp (r * t) * (Real.exp (-r * t) *
                  ‖WithLp.toLp 2 (slowRowsF ℓ *ᵥ (E t *ᵥ v.ofLp)) -
                    WithLp.toLp 2 (exp (t • MF ℓ i) *ᵥ (slowRowsF ℓ *ᵥ v.ofLp))‖) := by
                rw [← mul_assoc, hcancel, one_mul]; rfl
            _ ≤ Real.exp (r * t) * (C_dx * ε * ‖v‖) := mul_le_mul_of_nonneg_left hdx_t (Real.exp_pos _).le
            _ ≤ Real.exp (r * t) * (C_dx * (Real.exp (-γ * t / (2 * ε)) + ε) * ‖v‖) := by
                gcongr; linarith [Real.exp_pos (-γ * t / (2 * ε))]
            _ = _ := by ring
        have h2 : ‖WithLp.toLp 2 (fastRowsF ℓ *ᵥ (E t *ᵥ v.ofLp))‖ ≤
            C_z * (Real.exp (-γ * t / (2 * ε)) + ε) * Real.exp (r * t) * ‖v‖ := by
          calc _ = Real.exp (r * t) * (Real.exp (-r * t) *
                  ‖WithLp.toLp 2 (fastRowsF ℓ *ᵥ (E t *ᵥ v.ofLp))‖) := by
                rw [← mul_assoc, hcancel, one_mul]
            _ ≤ Real.exp (r * t) * (C_z * (Real.exp (-γ * t / (2 * ε)) + ε) * ‖v‖) :=
                mul_le_mul_of_nonneg_left hz_t (Real.exp_pos _).le
            _ = _ := by ring
        linarith
      rw [hrecover_phys t, hrecover_slow t,
        show TF_inv ℓ i * E t * TF ℓ i - TF_inv ℓ i * blockMat ℓ (exp (t • MF ℓ i)) 0 0 0 * TF ℓ i =
          TF_inv ℓ i * (E t - blockMat ℓ (exp (t • MF ℓ i)) 0 0 0) * TF ℓ i by
          simp [mul_sub, sub_mul]]
      calc ‖TF_inv ℓ i * (E t - blockMat ℓ (exp (t • MF ℓ i)) 0 0 0) * TF ℓ i‖
          ≤ ‖TF_inv ℓ i‖ * ‖E t - blockMat ℓ (exp (t • MF ℓ i)) 0 0 0‖ * ‖TF ℓ i‖ :=
            (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ MTi * ((C_dx + C_z) * (Real.exp (-γ * t / (2 * ε)) + ε) * Real.exp (r * t)) * MT := by gcongr
        _ = C_slow * (Real.exp (-γ * t / (2 * ε)) + ε) * Real.exp (r * t) := by
            simp only [C_slow]; ring
  · exact ⟨1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
      fun _ _ _ i hi => (hne ⟨i, hi⟩).elim⟩

/-- Lemma 2.2 (uniform exponential bound on a single dwell for any `r > a`). -/
lemma single_dwell_exp_bound {K : Set (Mode d)} (hM : Model K) {r : ℝ}
    (hr : slowMax K < (r : EReal)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ i ∈ K, ∀ t : ℝ, 0 ≤ t → ‖exp (t • physical ε i)‖ ≤ C * Real.exp (r * t) := by
  choose Ce _ _ δℓ hCe _ _ hδℓ hbd using fun ℓ : Fin (d + 1) => stratum_dwell_estimates hM ℓ hr
  refine ⟨∑ ℓ : Fin (d + 1), Ce ℓ,
    (Finset.univ : Finset (Fin (d + 1))).inf' Finset.univ_nonempty δℓ,
    Finset.sum_pos (fun ℓ _ => hCe ℓ) Finset.univ_nonempty,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun ℓ _ => hδℓ ℓ),
    fun ε hε0 hεδ i hi t ht => ?_⟩
  have hεℓ : ε < δℓ i.1 := hεδ.trans_le (Finset.inf'_le _ (Finset.mem_univ _))
  exact ((hbd i.1 ε hε0 hεℓ i ⟨hi, rfl⟩).1 t ht).trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun ℓ _ => (hCe ℓ).le) (Finset.mem_univ _))
      (Real.exp_pos _).le)

/-- Lemma 2.2 (uniform slow limit `(2.4)` on compact positive time intervals `[h, H]`). -/
lemma single_dwell_slow_limit {K : Set (Mode d)} (hM : Model K)
    {h H η : ℝ} (hh : 0 < h) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ i ∈ K, ∀ t ∈ Set.Icc h H,
        ‖exp (t • physical ε i) - J i * exp (t • M i) * q i‖ < η := by
  obtain ⟨a, _, _, ha_eq, _, _, _⟩ := slowMax_eq_coe_and_attained hM
  let r := a + 1
  have hr : slowMax K < (r : EReal) := by rw [ha_eq]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
  choose _ Cs γℓ δℓ _ hCs hγℓ hδℓ hbd using fun ℓ : Fin (d + 1) => stratum_dwell_estimates hM ℓ hr
  let C := ∑ ℓ : Fin (d + 1), Cs ℓ
  have hCpos : 0 < C := Finset.sum_pos (fun ℓ _ => hCs ℓ) Finset.univ_nonempty
  let γ := (Finset.univ : Finset (Fin (d + 1))).inf' Finset.univ_nonempty γℓ
  have hγpos : 0 < γ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun ℓ _ => hγℓ ℓ)
  let δ₀ := (Finset.univ : Finset (Fin (d + 1))).inf' Finset.univ_nonempty δℓ
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun ℓ _ => hδℓ ℓ)
  let E_H := Real.exp (|r| * max H 0)
  have hL_pos : 0 < Real.log (4 * C * E_H / η + 2) + 1 := by
    have hnn : 0 ≤ 4 * C * E_H / η := by positivity
    have : 0 ≤ Real.log (4 * C * E_H / η + 2) := Real.log_nonneg (by linarith)
    linarith
  let δ := min δ₀ (min (η / (4 * C * E_H)) (γ * h / (2 * (Real.log (4 * C * E_H / η + 2) + 1))))
  refine ⟨δ, by positivity, fun ε hε0 hεδ i hi t ht => ?_⟩
  have hεℓ : ε < δℓ i.1 := (hεδ.trans_le (min_le_left _ _)).trans_le (Finset.inf'_le _ (Finset.mem_univ _))
  have hCℓ : Cs i.1 ≤ C := Finset.single_le_sum (fun ℓ _ => (hCs ℓ).le) (Finset.mem_univ _)
  have hγi : γ ≤ γℓ i.1 := Finset.inf'_le _ (Finset.mem_univ _)
  have hrt : Real.exp (r * t) ≤ E_H := Real.exp_le_exp.mpr
    (mul_le_mul (le_abs_self r) (ht.2.trans (le_max_left _ _)) (hh.le.trans ht.1) (abs_nonneg r))
  have hterm1 : Real.exp (-γℓ i.1 * t / (2 * ε)) < η / (4 * C * E_H) := by
    have hε_fast : ε < γ * h / (2 * (Real.log (4 * C * E_H / η + 2) + 1)) :=
      hεδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := mul_lt_mul_of_pos_right hε_fast (by positivity : 0 < 2 * (Real.log (4 * C * E_H / η + 2) + 1))
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    have harg : Real.log (4 * C * E_H / η + 2) < γℓ i.1 * t / (2 * ε) := by
      rw [lt_div_iff₀ (by positivity : 0 < 2 * ε)]
      have hgt : γ * h ≤ γℓ i.1 * t := by nlinarith [ht.1]
      nlinarith
    have hexp := Real.exp_lt_exp.mpr harg
    rw [Real.exp_log (by positivity)] at hexp
    have hinv : Real.exp (-γℓ i.1 * t / (2 * ε)) = (Real.exp (γℓ i.1 * t / (2 * ε)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv, show η / (4 * C * E_H) = (4 * C * E_H / η)⁻¹ by field_simp]
    exact inv_strictAnti₀ (by positivity) (by linarith)
  have hterm2 : ε < η / (4 * C * E_H) :=
    hεδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  calc ‖exp (t • physical ε i) - J i * exp (t • M i) * q i‖
      ≤ Cs i.1 * (Real.exp (-γℓ i.1 * t / (2 * ε)) + ε) * Real.exp (r * t) :=
        (hbd i.1 ε hε0 hεℓ i ⟨hi, rfl⟩).2 t (hh.le.trans ht.1)
    _ ≤ C * (Real.exp (-γℓ i.1 * t / (2 * ε)) + ε) * E_H := by gcongr
    _ < C * (η / (4 * C * E_H) + η / (4 * C * E_H)) * E_H := by
        have hpos : 0 < C * E_H := by positivity
        nlinarith
    _ = η / 2 := by field_simp [hCpos.ne', (show E_H ≠ 0 by positivity)]; ring
    _ < η := by linarith

/-- Uniform convergence `exp (√ε • physical ε i) → proj i` as `ε → 0⁺`. -/
lemma single_dwell_sqrt_limit {K : Set (Mode d)} (hM : Model K) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ i ∈ K, ‖exp (Real.sqrt ε • physical ε i) - proj i‖ < η := by
  obtain ⟨a, _, _, ha_eq, _, _, _⟩ := slowMax_eq_coe_and_attained hM
  let r := a + 1
  have hr : slowMax K < (r : EReal) := by rw [ha_eq]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
  choose _ Cs γℓ δℓ _ hCs hγℓ hδℓ hbd using fun ℓ : Fin (d + 1) => stratum_dwell_estimates hM ℓ hr
  let C := ∑ ℓ : Fin (d + 1), Cs ℓ
  have hCpos : 0 < C := Finset.sum_pos (fun ℓ _ => hCs ℓ) Finset.univ_nonempty
  let γ := (Finset.univ : Finset (Fin (d + 1))).inf' Finset.univ_nonempty γℓ
  have hγpos : 0 < γ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun ℓ _ => hγℓ ℓ)
  let δ₀ := (Finset.univ : Finset (Fin (d + 1))).inf' Finset.univ_nonempty δℓ
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun ℓ _ => hδℓ ℓ)
  -- Uniform bound on ‖J i‖, ‖q i‖, ‖M i‖ over K
  have hunif : ∃ B : ℝ, 1 ≤ B ∧ ∀ i ∈ K,
      ‖J i‖ ≤ B ∧ ‖q i‖ ≤ B ∧ ‖M i‖ ≤ B := by
    have hstr : ∀ ℓ : Fin (d + 1), ∃ B : ℝ, 0 ≤ B ∧ ∀ i ∈ stratum K ℓ,
        ‖JF ℓ i‖ ≤ B ∧ ‖qF ℓ i‖ ≤ B ∧ ‖MF ℓ i‖ ≤ B := by
      intro ℓ
      have hc := isCompact_stratum hM.2.2.1 ℓ
      obtain ⟨RJ, hRJ⟩ := (hc.image_of_continuousOn (continuousOn_JF hM ℓ)).isBounded.subset_closedBall (0 : Rect d ℓ.val)
      obtain ⟨Rq, hRq⟩ := (hc.image_of_continuousOn (continuousOn_qF ℓ)).isBounded.subset_closedBall (0 : Rect ℓ.val d)
      obtain ⟨RM, hRM⟩ := (hc.image_of_continuousOn (continuousOn_MF hM ℓ)).isBounded.subset_closedBall (0 : Mat ℓ.val)
      refine ⟨max (max RJ Rq) (max RM 0), le_trans (le_max_right _ _) (le_max_right _ _), fun i hi => ?_⟩
      have h1 := hRJ ⟨i, hi, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at h1
      have h2 := hRq ⟨i, hi, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at h2
      have h3 := hRM ⟨i, hi, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at h3
      exact ⟨h1.trans ((le_max_left _ _).trans (le_max_left _ _)),
             h2.trans ((le_max_right _ _).trans (le_max_left _ _)),
             h3.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    choose Bℓ hBℓ hBℓ_bd using hstr
    refine ⟨1 + ∑ ℓ : Fin (d + 1), Bℓ ℓ, by linarith [Finset.sum_nonneg (s := Finset.univ) fun ℓ _ => hBℓ ℓ], fun i hi => ?_⟩
    have hle := Finset.single_le_sum (fun ℓ _ => hBℓ ℓ) (Finset.mem_univ i.1)
    have ⟨h1, h2, h3⟩ := hBℓ_bd i.1 i ⟨hi, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · have : J i = JF i.1 i := rfl; rw [this]; linarith
    · have : q i = qF i.1 i := rfl; rw [this]; linarith
    · have : M i = MF i.1 i := rfl; rw [this]; linarith
  obtain ⟨B, hB1, hB_bd⟩ := hunif
  let Er := Real.exp |r|
  have hL_pos' : 0 < Real.log (8 * C * Er / η + 2) + 1 := by
    have hnn : 0 ≤ 8 * C * Er / η := by positivity
    have : 0 ≤ Real.log (8 * C * Er / η + 2) := Real.log_nonneg (by linarith)
    linarith
  let δ := min δ₀ (min 1 (min (η / (8 * C * Er))
    (min ((γ / (2 * (Real.log (8 * C * Er / η + 2) + 1))) ^ 2)
         ((η / (4 * B ^ 3 * Real.exp B + 1)) ^ 2))))
  refine ⟨δ, by positivity, fun ε hε0 hεδ i hi => ?_⟩
  have hεℓ : ε < δℓ i.1 := (hεδ.trans_le (min_le_left _ _)).trans_le (Finset.inf'_le _ (Finset.mem_univ _))
  have hε1 : ε ≤ 1 := (hεδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hsq_le1 : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt hε1
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hCℓ : Cs i.1 ≤ C := Finset.single_le_sum (fun ℓ _ => (hCs ℓ).le) (Finset.mem_univ _)
  have hγi : γ ≤ γℓ i.1 := Finset.inf'_le _ (Finset.mem_univ _)
  have hrt : Real.exp (r * Real.sqrt ε) ≤ Er := Real.exp_le_exp.mpr
    (by simpa using mul_le_mul (le_abs_self r) hsq_le1 hsq_pos.le (abs_nonneg r))
  have hterm1 : Real.exp (-γℓ i.1 * Real.sqrt ε / (2 * ε)) < η / (8 * C * Er) := by
    have hε_f : ε < (γ / (2 * (Real.log (8 * C * Er / η + 2) + 1))) ^ 2 :=
      hεδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hsq_f : Real.sqrt ε < γ / (2 * (Real.log (8 * C * Er / η + 2) + 1)) := by
      have := Real.sqrt_lt_sqrt hε0.le hε_f
      rwa [Real.sqrt_sq (by positivity)] at this
    have hratio : γℓ i.1 * Real.sqrt ε / (2 * ε) = γℓ i.1 / (2 * Real.sqrt ε) := by
      calc γℓ i.1 * Real.sqrt ε / (2 * ε)
          = γℓ i.1 * Real.sqrt ε / (2 * (Real.sqrt ε * Real.sqrt ε)) := by
            rw [Real.mul_self_sqrt hε0.le]
        _ = γℓ i.1 / (2 * Real.sqrt ε) := by field_simp [hsq_pos.ne']
    have harg : Real.log (8 * C * Er / η + 2) < γℓ i.1 * Real.sqrt ε / (2 * ε) := by
      rw [hratio, lt_div_iff₀ (by positivity)]
      have hm := mul_lt_mul_of_pos_right hsq_f (by positivity : 0 < 2 * (Real.log (8 * C * Er / η + 2) + 1))
      rw [div_mul_cancel₀ _ (by positivity)] at hm
      nlinarith
    have hexp := Real.exp_lt_exp.mpr harg
    rw [Real.exp_log (by positivity)] at hexp
    have hinv : Real.exp (-γℓ i.1 * Real.sqrt ε / (2 * ε)) = (Real.exp (γℓ i.1 * Real.sqrt ε / (2 * ε)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv, show η / (8 * C * Er) = (8 * C * Er / η)⁻¹ by field_simp]
    exact inv_strictAnti₀ (by positivity) (by linarith)
  have hterm2 : ε < η / (8 * C * Er) :=
    hεδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hpart1 : ‖exp (Real.sqrt ε • physical ε i) - J i * exp (Real.sqrt ε • M i) * q i‖ < η / 2 := by
    calc _ ≤ Cs i.1 * (Real.exp (-γℓ i.1 * Real.sqrt ε / (2 * ε)) + ε) * Real.exp (r * Real.sqrt ε) :=
          (hbd i.1 ε hε0 hεℓ i ⟨hi, rfl⟩).2 (Real.sqrt ε) hsq_pos.le
      _ ≤ C * (Real.exp (-γℓ i.1 * Real.sqrt ε / (2 * ε)) + ε) * Er := by gcongr
      _ < C * (η / (8 * C * Er) + η / (8 * C * Er)) * Er := by
          have : 0 < C * Er := by positivity
          nlinarith
      _ = η / 4 := by field_simp [hCpos.ne', (show Er ≠ 0 by positivity)]; ring
      _ < η / 2 := by linarith
  have hpart2 : ‖J i * exp (Real.sqrt ε • M i) * q i - proj i‖ < η / 2 := by
    have ⟨hJi, hqi, hMi⟩ := hB_bd i hi
    have hℓ_pos : 1 ≤ ell i := (hM.2.2.2 i hi).1
    let : NeZero (ell i) := ⟨by omega⟩
    have hexp_diff : ‖exp (Real.sqrt ε • M i) - 1‖ ≤ B * Real.exp B * Real.sqrt ε := by
      let := NormedAlgebra.restrictScalars ℚ ℝ (Mat (ell i))
      have h := norm_exp_add_sub_le_of_exp_bound (A := (0 : Mat (ell i))) (B := M i) (C := 1)
        zero_le_one (fun s _ => by simp) hsq_pos.le
      simp only [zero_add, smul_zero, NormedSpace.exp_zero, one_pow, one_mul] at h
      exact h.trans (by
        calc ‖M i‖ * Real.sqrt ε * Real.exp (‖M i‖ * Real.sqrt ε)
            ≤ B * Real.sqrt ε * Real.exp B := by gcongr; nlinarith
          _ = B * Real.exp B * Real.sqrt ε := by ring)
    have hε_s : ε < (η / (4 * B ^ 3 * Real.exp B + 1)) ^ 2 :=
      hεδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have hsq_s : Real.sqrt ε < η / (4 * B ^ 3 * Real.exp B + 1) := by
      have := Real.sqrt_lt_sqrt hε0.le hε_s
      rwa [Real.sqrt_sq (by positivity)] at this
    calc ‖J i * exp (Real.sqrt ε • M i) * q i - proj i‖
        = ‖J i * (exp (Real.sqrt ε • M i) - 1) * q i‖ := by
          unfold proj; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ ≤ ‖J i‖ * ‖exp (Real.sqrt ε • M i) - 1‖ * ‖q i‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ B * (B * Real.exp B * Real.sqrt ε) * B := by gcongr
      _ = B ^ 3 * Real.exp B * Real.sqrt ε := by ring
      _ < (4 * B ^ 3 * Real.exp B + 1) * (η / (4 * B ^ 3 * Real.exp B + 1)) / 2 := by
          have : 0 < B ^ 3 * Real.exp B := by positivity
          have hm := mul_lt_mul_of_pos_left hsq_s (by positivity : 0 < 4 * B ^ 3 * Real.exp B + 1)
          rw [mul_div_cancel₀ _ (by positivity)] at hm
          nlinarith
      _ = η / 2 := by field_simp [show 4 * B ^ 3 * Real.exp B + 1 ≠ 0 by positivity]
  have htri := norm_add_le
    (exp (Real.sqrt ε • physical ε i) - J i * exp (Real.sqrt ε • M i) * q i)
    (J i * exp (Real.sqrt ε • M i) * q i - proj i)
  rw [sub_add_sub_cancel] at htri
  linarith

/-! ### Immediate lower bounds: `slowMax ≤ bar` and `slowMax ≤ lowerLimit` -/

lemma slowMax_le_bar {K : Set (Mode d)} (hM : Model K) : slowMax K ≤ bar K := by
  obtain ⟨a, i, z, ha_eq, hi, hz, hre⟩ := slowMax_eq_coe_and_attained hM
  rw [ha_eq]
  have hℓ_pos : 1 ≤ ell i := (hM.2.2.2 i hi).1
  letI : NeZero (ell i) := ⟨by omega⟩
  have hgr : ∀ t : ℝ, 0 ≤ t → Real.exp (t * a) ≤ gelfandRadius (toCLM (exp (t • M i))) := by
    intro t ht; rw [← hre]; exact gelfandRadius_exp_ge_of_mem_eigenvalues (M i) hz ht
  refine le_growth_of_exp_bound (C := (2 : ℝ)⁻¹) (T := 1) (by norm_num) fun t ht => ?_
  have hobs : ENNReal.ofReal ‖exp (t • M i)‖ ≤ slowWorst K {1} t := by
    refine le_iSup_of_le ⟨i, hi⟩ (le_iSup_of_le ⟨i, hi⟩ (le_iSup_of_le (1 : Mat (ell i))
      (le_iSup_of_le (0 : ℝ) (le_iSup_of_le Reduced.start (le_iSup_of_le (by linarith) ?_)))))
    simp
  refine le_trans ?_ hobs
  refine ENNReal.ofReal_le_ofReal ?_
  have hnorm : Real.exp (t * a) ≤ ‖exp (t • M i)‖ :=
    (hgr t (by linarith)).trans (gelfandRadius_le_norm _)
  have : 0 < Real.exp (a * t) := Real.exp_pos _
  rw [mul_comm t a] at hnorm
  linarith

lemma slowMax_le_lowerLimit {K : Set (Mode d)} (hM : Model K) :
    slowMax K ≤ liminf (exponent K) (𝓝[>] 0) := by
  obtain ⟨a, i, z, ha_eq, hi, hz, hre⟩ := slowMax_eq_coe_and_attained hM
  rw [ha_eq]
  by_contra! hn
  obtain ⟨b, hb, hba⟩ := EReal.exists_between_coe_real hn
  have hba' : b < a := EReal.coe_lt_coe_iff.mp hba
  -- At t = 1, gelfandRadius (J i * exp (1 • M i) * q i) ≥ exp a > exp b
  have hℓ_pos : 1 ≤ ell i := (hM.2.2.2 i hi).1
  letI : NeZero (ell i) := ⟨by omega⟩
  have hgr_ge : Real.exp a ≤ gelfandRadius (toCLM (J i * exp ((1 : ℝ) • M i) * q i)) := by
    have hpow : ∀ m : ℕ, (J i * exp ((1 : ℝ) • M i) * q i) ^ (m + 1) =
        J i * (exp ((1 : ℝ) • M i)) ^ (m + 1) * q i := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih,
          show (J i * (exp ((1 : ℝ) • M i)) ^ (m + 1) * q i) * (J i * exp ((1 : ℝ) • M i) * q i) =
            J i * ((exp ((1 : ℝ) • M i)) ^ (m + 1) * ((q i * J i) * exp ((1 : ℝ) • M i))) * q i by
            simp only [Matrix.mul_assoc],
          q_mul_J hM hi, Matrix.one_mul, ← pow_succ]
    have hgrM : Real.exp a ≤ gelfandRadius (toCLM (exp ((1 : ℝ) • M i))) := by
      have := gelfandRadius_exp_ge_of_mem_eigenvalues (M i) hz zero_le_one
      rwa [one_mul, hre] at this
    have hnorm_qJ : 0 < ‖q i‖ * ‖J i‖ := by
      have h1 : (1 : Mat (ell i)) = q i * J i := (q_mul_J hM hi).symm
      have hle : (1 : ℝ) ≤ ‖q i‖ * ‖J i‖ := by
        calc (1 : ℝ) = ‖(1 : Mat (ell i))‖ := by simp
          _ = ‖q i * J i‖ := by rw [h1]
          _ ≤ ‖q i‖ * ‖J i‖ := Matrix.l2_opNorm_mul _ _
      linarith
    have hle_pow : ∀ m : ℕ, ‖(toCLM (exp ((1 : ℝ) • M i))) ^ (m + 1)‖ ≤
        (‖q i‖ * ‖J i‖) * ‖(toCLM (J i * exp ((1 : ℝ) • M i) * q i)) ^ (m + 1)‖ := by
      intro m
      have heq : (exp ((1 : ℝ) • M i)) ^ (m + 1) =
          q i * (J i * exp ((1 : ℝ) • M i) * q i) ^ (m + 1) * J i := by
        rw [hpow m,
          show q i * (J i * (exp ((1 : ℝ) • M i)) ^ (m + 1) * q i) * J i =
            (q i * J i) * (exp ((1 : ℝ) • M i)) ^ (m + 1) * (q i * J i) by
            simp only [Matrix.mul_assoc],
          q_mul_J hM hi, Matrix.one_mul, Matrix.mul_one]
      rw [← toCLM_pow, norm_toCLM, heq, ← toCLM_pow, norm_toCLM]
      calc ‖q i * (J i * exp ((1 : ℝ) • M i) * q i) ^ (m + 1) * J i‖
          ≤ ‖q i‖ * ‖(J i * exp ((1 : ℝ) • M i) * q i) ^ (m + 1)‖ * ‖J i‖ :=
            (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ = (‖q i‖ * ‖J i‖) * ‖(J i * exp ((1 : ℝ) • M i) * q i) ^ (m + 1)‖ := by ring
    have hgr_le : gelfandRadius (toCLM (exp ((1 : ℝ) • M i))) ≤
        gelfandRadius (toCLM (J i * exp ((1 : ℝ) • M i) * q i)) := by
      have ht1 := tendsto_gelfandRadius (toCLM (exp ((1 : ℝ) • M i)))
      have ht2 := tendsto_gelfandRadius (toCLM (J i * exp ((1 : ℝ) • M i) * q i))
      have hshift1 := ht1.comp (tendsto_add_atTop_nat 1)
      have hshift2 := ht2.comp (tendsto_add_atTop_nat 1)
      have hC_lim : Tendsto (fun m : ℕ => (‖q i‖ * ‖J i‖) ^ (((m + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have hlim := ((continuousAt_const (y := ‖q i‖ * ‖J i‖)).rpow continuousAt_id
          (Or.inl hnorm_qJ.ne')).tendsto.comp h0
        simpa [Function.comp_def] using hlim
      exact le_of_tendsto_of_tendsto hshift1 (by simpa using hC_lim.mul hshift2)
        (Eventually.of_forall fun m => by
          dsimp
          rw [← Real.mul_rpow hnorm_qJ.le (norm_nonneg _), one_smul]
          have hpow_le := hle_pow m
          simp only [one_smul] at hpow_le
          have hcast : ((m : ℝ) + 1)⁻¹ = ((m + 1 : ℕ) : ℝ)⁻¹ := by push_cast; rfl
          rw [hcast]
          exact Real.rpow_le_rpow (norm_nonneg _) hpow_le
            (inv_nonneg.mpr (Nat.cast_nonneg (m + 1))))
    exact hgrM.trans hgr_le
  have hgt : Real.exp b < gelfandRadius (toCLM (J i * exp ((1 : ℝ) • M i) * q i)) :=
    (Real.exp_lt_exp.mpr hba').trans_le hgr_ge
  letI : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    haveI : Nonempty (Fin d) := ⟨⟨0, by linarith [hM.1]⟩⟩
    infer_instance
  have hnhd := SwitchedDAE.radius_lower hgt
  obtain ⟨η, hηpos, hη⟩ := Metric.eventually_nhds_iff.mp hnhd
  obtain ⟨δ, hδpos, hδ⟩ := single_dwell_slow_limit hM zero_lt_one hηpos (H := 1)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, (b : EReal) ≤ exponent K ε := by
    filter_upwards [Ioo_mem_nhdsGT hδpos] with ε hε
    have hdist : dist (toCLM (exp ((1 : ℝ) • physical ε i)))
        (toCLM (J i * exp ((1 : ℝ) • M i) * q i)) < η := by
      rw [dist_eq_norm, ← toCLM_sub, norm_toCLM]
      exact hδ ε hε.1 hε.2 i hi 1 ⟨le_rfl, le_rfl⟩
    have hgr_ε : Real.exp b < gelfandRadius (toCLM (exp ((1 : ℝ) • physical ε i))) := hη hdist
    have h1 := (SwitchedDAE.le_log_rate (m := ENNReal.ofReal (gelfandRadius (toCLM (exp ((1 : ℝ) • physical ε i)))))
      zero_lt_one (b := b)).mpr (by rw [mul_one]; exact ENNReal.ofReal_le_ofReal hgr_ε.le)
    exact h1.trans (single_flow_le_exponent hi zero_lt_one)
  have hle : (b : EReal) ≤ liminf (exponent K) (𝓝[>] 0) :=
    le_liminf_of_le (by isBoundedDefault) hev
  exact not_lt_of_ge hle hb

end Stratify
end ImpulsiveProof


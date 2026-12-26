module
public import Contact43.Algebra

/-!
# Uniform expansion of completed words and windows (Lemma 4.4)

Proves the uniform growth, first-variation, and second-order remainder bounds for completed fast
words and for subinterval-activated words on any invariant quotient `V` with bounded
`quotientFast K V`, via exact prefix telescoping and elementary exponential bounds.
Also proves `slowMax K ≤ contactRate K V` and `contactRate K V < ⊤`.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace MeasureTheory intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace ImpulsiveProof

variable {d : ℕ} {K : Set (Mode d)}

/-! ### Single-dwell perturbation estimates -/

/-- Completed single dwell with perturbation `z • G i` active only on `[t₁, t₂] ⊆ [0, s]`. -/
def dwellActive (i : Mode d) (s t₁ t₂ z : ℝ) : Mat d :=
  R i * exp ((s - t₂) • F i) * exp ((t₂ - t₁) • (F i + z • G i)) * exp (t₁ • F i)

/-- First derivative of `dwellActive i s t₁ t₂` at `z = 0`. -/
def dwellDeriv (i : Mode d) (s t₁ t₂ : ℝ) : Mat d :=
  R i * ∫ u in t₁..t₂, exp ((s - u) • F i) * G i * exp (u • F i)

@[simp] lemma dwellActive_zero (i : Mode d) (s t₁ t₂ : ℝ) :
    dwellActive i s t₁ t₂ 0 = U i s := by
  simp only [dwellActive, U, zero_smul, add_zero, Matrix.mul_assoc, ← mat_exp_add_smul]
  have h : s - t₂ + (t₂ - t₁) + t₁ = s := by ring
  rw [h]

lemma dwellActive_full (i : Mode d) (s z : ℝ) :
    dwellActive i s 0 s z = R i * exp (s • (F i + z • G i)) := by
  simp [dwellActive]

/-- Uniform bounds on `R i`, `exp (s • F i)`, and `G i` over compact `K`. -/
lemma uniform_fast_constants (hM : Model K) :
    ∃ C_F M_R M_G : ℝ, 1 ≤ C_F ∧ 1 ≤ M_R ∧ 1 ≤ M_G ∧
      (∀ i ∈ K, ∀ s : ℝ, 0 ≤ s → ‖exp (s • F i)‖ ≤ C_F) ∧
      (∀ i ∈ K, ‖R i‖ ≤ M_R) ∧
      (∀ i ∈ K, ‖G i‖ ≤ M_G) := by
  obtain ⟨CF, hCF, hCF_bd⟩ := single_dwell_fast_bound hM
  obtain ⟨RR, hRR⟩ := (hM.2.2.1.image_of_continuousOn
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousOn).isBounded.subset_closedBall (0 : Mat d)
  obtain ⟨RG, hRG⟩ := (hM.2.2.1.image_of_continuousOn (continuousOn_G hM)).isBounded.subset_closedBall (0 : Mat d)
  refine ⟨CF, max RR 1, max RG 1, hCF, le_max_right _ _, le_max_right _ _, hCF_bd,
    fun i hi => by
      have hm := hRR ⟨i, hi, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hm.trans (le_max_left _ _),
    fun i hi => by
      have hm := hRG ⟨i, hi, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hm.trans (le_max_left _ _)⟩

/-- Single-dwell Duhamel expansion for `exp (τ • (A + z • B))` when `‖exp (s • A)‖ ≤ C`. -/
private lemma exp_pert_bounds {n : ℕ} [NeZero n] {A B : Mat n} {C M_B : ℝ}
    (hC : 1 ≤ C) (hA : ∀ s : ℝ, 0 ≤ s → ‖exp (s • A)‖ ≤ C) (hB : ‖B‖ ≤ M_B) (hMB : 0 ≤ M_B)
    {τ : ℝ} (hτ : 0 ≤ τ) (z : ℝ) :
    ‖exp (τ • (A + z • B))‖ ≤ C * Real.exp (C * M_B * |z| * τ) ∧
    ‖exp (τ • (A + z • B)) - exp (τ • A)‖ ≤
      C ^ 2 * M_B * |z| * τ * Real.exp (C * M_B * |z| * τ) ∧
    ‖exp (τ • (A + z • B)) - exp (τ • A) -
      z • ∫ u in (0 : ℝ)..τ, exp ((τ - u) • A) * B * exp (u • A)‖ ≤
      C ^ 3 * M_B ^ 2 * (|z| * τ) ^ 2 * Real.exp (C * M_B * |z| * τ) := by
  have hzB : ‖z • B‖ ≤ |z| * M_B := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hB (abs_nonneg z)
  have h0 : ∀ s : ℝ, 0 ≤ s → ‖exp (s • (A + z • B))‖ ≤ C * Real.exp (C * M_B * |z| * s) := by
    intro s hs
    have h := norm_exp_add_le_of_exp_bound (A := A) (B := z • B) (C := C) (by linarith) hA hs
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have h1 : ‖z • B‖ * s ≤ |z| * M_B * s := mul_le_mul_of_nonneg_right hzB hs
      nlinarith)) (by linarith))
  have h1 : ∀ s : ℝ, 0 ≤ s → ‖exp (s • (A + z • B)) - exp (s • A)‖ ≤
      C ^ 2 * M_B * |z| * s * Real.exp (C * M_B * |z| * s) := by
    intro s hs
    have h := norm_exp_add_sub_le_of_exp_bound (A := A) (B := z • B) (C := C) (by linarith) hA hs
    refine h.trans ?_
    have harg : C * ‖z • B‖ * s ≤ C * M_B * |z| * s := by
      have h1' : ‖z • B‖ * s ≤ |z| * M_B * s := mul_le_mul_of_nonneg_right hzB hs
      nlinarith
    calc C ^ 2 * ‖z • B‖ * s * Real.exp (C * ‖z • B‖ * s)
        ≤ C ^ 2 * (|z| * M_B) * s * Real.exp (C * M_B * |z| * s) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hzB (sq_nonneg C)) hs)
            (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (by positivity)
      _ = C ^ 2 * M_B * |z| * s * Real.exp (C * M_B * |z| * s) := by ring
  refine ⟨h0 τ hτ, h1 τ hτ, ?_⟩
  have hduh : exp (τ • (A + z • B)) - exp (τ • A) =
      z • ∫ u in (0 : ℝ)..τ, exp ((τ - u) • A) * B * exp (u • (A + z • B)) := by
    have h := duhamel_left A (z • B) τ
    rw [h]
    have hpull : (fun u : ℝ => exp ((τ - u) • A) * (z • B) * exp (u • (A + z • B))) =
        fun u : ℝ => z • (exp ((τ - u) • A) * B * exp (u • (A + z • B))) := by
      ext u; simp
    rw [hpull, intervalIntegral.integral_smul]
  have hint1 : IntervalIntegrable
      (fun u : ℝ => exp ((τ - u) • A) * B * exp (u • (A + z • B))) volume 0 τ :=
    ((((continuous_mat_exp_smul A).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (continuous_mat_exp_smul (A + z • B))).intervalIntegrable 0 τ
  have hint2 : IntervalIntegrable
      (fun u : ℝ => exp ((τ - u) • A) * B * exp (u • A)) volume 0 τ :=
    ((((continuous_mat_exp_smul A).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (continuous_mat_exp_smul A)).intervalIntegrable 0 τ
  have hsub : exp (τ • (A + z • B)) - exp (τ • A) -
      z • ∫ u in (0 : ℝ)..τ, exp ((τ - u) • A) * B * exp (u • A) =
      z • ∫ u in (0 : ℝ)..τ, exp ((τ - u) • A) * B * (exp (u • (A + z • B)) - exp (u • A)) := by
    rw [hduh, ← smul_sub, ← intervalIntegral.integral_sub hint1 hint2]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => by rw [← mul_sub]
  rw [hsub, norm_smul, Real.norm_eq_abs]
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hτ
    (f := fun u => exp ((τ - u) • A) * B * (exp (u • (A + z • B)) - exp (u • A)))
  have hmono : ∫ u in (0 : ℝ)..τ, ‖exp ((τ - u) • A) * B * (exp (u • (A + z • B)) - exp (u • A))‖ ≤
      ∫ _ in (0 : ℝ)..τ, C ^ 3 * M_B ^ 2 * |z| * τ * Real.exp (C * M_B * |z| * τ) := by
    refine intervalIntegral.integral_mono_on hτ ?_ intervalIntegrable_const fun u hu => ?_
    · exact ((((continuous_mat_exp_smul A).comp (continuous_const.sub continuous_id)).mul
        continuous_const).mul ((continuous_mat_exp_smul (A + z • B)).sub
          (continuous_mat_exp_smul A))).norm.intervalIntegrable 0 τ
    · calc ‖exp ((τ - u) • A) * B * (exp (u • (A + z • B)) - exp (u • A))‖
          ≤ ‖exp ((τ - u) • A)‖ * ‖B‖ * ‖exp (u • (A + z • B)) - exp (u • A)‖ :=
            (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ C * M_B * (C ^ 2 * M_B * |z| * u * Real.exp (C * M_B * |z| * u)) := by
            gcongr
            · exact hA (τ - u) (sub_nonneg.mpr hu.2)
            · exact h1 u hu.1
        _ ≤ C * M_B * (C ^ 2 * M_B * |z| * τ * Real.exp (C * M_B * |z| * τ)) := by
            gcongr
            · exact hu.2
            · exact hu.2
        _ = C ^ 3 * M_B ^ 2 * |z| * τ * Real.exp (C * M_B * |z| * τ) := by ring
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  calc |z| * _
      ≤ |z| * (τ * (C ^ 3 * M_B ^ 2 * |z| * τ * Real.exp (C * M_B * |z| * τ))) := by
        gcongr; exact hnorm.trans hmono
    _ = C ^ 3 * M_B ^ 2 * (|z| * τ) ^ 2 * Real.exp (C * M_B * |z| * τ) := by ring

/-- Single-dwell difference, derivative, and remainder estimates on `dwellActive`. -/
lemma dwellActive_estimates {C_F M_R M_G : ℝ} (hCF : 1 ≤ C_F) (hMR : 1 ≤ M_R) (hMG : 1 ≤ M_G)
    {i : Mode d} (hA : ∀ s : ℝ, 0 ≤ s → ‖exp (s • F i)‖ ≤ C_F)
    (hR : ‖R i‖ ≤ M_R) (hG : ‖G i‖ ≤ M_G)
    {s t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ s) (z : ℝ) :
    let Δ := t₂ - t₁
    let c₀ := C_F * M_G
    let c₁ := M_R * C_F ^ 4 * M_G
    let c₂ := M_R * C_F ^ 5 * M_G ^ 2
    ‖dwellActive i s t₁ t₂ z - U i s‖ ≤ c₁ * |z| * Δ * Real.exp (c₀ * |z| * Δ) ∧
    ‖dwellDeriv i s t₁ t₂‖ ≤ c₁ * Δ ∧
    ‖dwellActive i s t₁ t₂ z - U i s - z • dwellDeriv i s t₁ t₂‖ ≤
      c₂ * (|z| * Δ) ^ 2 * Real.exp (c₀ * |z| * Δ) := by
  intro Δ c₀ c₁ c₂
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨?_, ?_, ?_⟩
    · rw [show dwellActive i s t₁ t₂ z - U i s = 0 from Subsingleton.elim _ _, norm_zero]
      have : 0 ≤ Δ := sub_nonneg.mpr h12; positivity
    · rw [show dwellDeriv i s t₁ t₂ = 0 from Subsingleton.elim _ _, norm_zero]
      have : 0 ≤ Δ := sub_nonneg.mpr h12; positivity
    · rw [show dwellActive i s t₁ t₂ z - U i s - z • dwellDeriv i s t₁ t₂ = 0 from Subsingleton.elim _ _, norm_zero]
      have : 0 ≤ Δ := sub_nonneg.mpr h12; positivity
  have _ : NeZero d := ⟨hd0⟩
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr h12
  have hst₂ : 0 ≤ s - t₂ := sub_nonneg.mpr ht₂
  have ⟨_, hdiff, hrem⟩ := exp_pert_bounds hCF hA hG (by linarith) hΔ z
  have hU_eq : U i s = R i * exp ((s - t₂) • F i) * exp (Δ • F i) * exp (t₁ • F i) := by
    simp only [U, Δ, Matrix.mul_assoc, ← mat_exp_add_smul]
    congr 3; ring
  have hD_eq : dwellDeriv i s t₁ t₂ =
      R i * exp ((s - t₂) • F i) *
        (∫ u in (0 : ℝ)..Δ, exp ((Δ - u) • F i) * G i * exp (u • F i)) * exp (t₁ • F i) := by
    unfold dwellDeriv
    let LL : Mat d →L[ℝ] Mat d :=
      ({ toFun := fun X => R i * exp ((s - t₂) • F i) * X * exp (t₁ • F i)
         map_add' := fun X Y => by simp [mul_add, add_mul]
         map_smul' := fun c X => by simp } :
        Mat d →ₗ[ℝ] Mat d).toContinuousLinearMap
    have hint : IntervalIntegrable (fun u => exp ((Δ - u) • F i) * G i * exp (u • F i)) volume 0 Δ :=
      ((((continuous_mat_exp_smul (F i)).comp (continuous_const.sub continuous_id)).mul
        continuous_const).mul (continuous_mat_exp_smul (F i))).intervalIntegrable 0 Δ
    change R i * ∫ u in t₁..t₂, exp ((s - u) • F i) * G i * exp (u • F i) =
      LL (∫ u in (0 : ℝ)..Δ, exp ((Δ - u) • F i) * G i * exp (u • F i))
    rw [(LL.intervalIntegral_comp_comm hint).symm]
    have hshift := intervalIntegral.integral_comp_add_right
      (fun u => exp ((s - u) • F i) * G i * exp (u • F i)) t₁ (a := 0) (b := Δ)
    simp only [zero_add, Δ, sub_add_cancel] at hshift
    rw [← hshift]
    let LR : Mat d →L[ℝ] Mat d :=
      ({ toFun := fun X => R i * X
         map_add' := fun X Y => mul_add _ X Y
         map_smul' := fun c X => mul_smul_comm c _ X } : Mat d →ₗ[ℝ] Mat d).toContinuousLinearMap
    have hint' : IntervalIntegrable
        (fun u => exp ((s - (u + t₁)) • F i) * G i * exp ((u + t₁) • F i)) volume 0 Δ :=
      ((((continuous_mat_exp_smul (F i)).comp (continuous_const.sub (continuous_id.add continuous_const))).mul
        continuous_const).mul ((continuous_mat_exp_smul (F i)).comp (continuous_id.add continuous_const))).intervalIntegrable 0 Δ
    change LR (∫ u in (0 : ℝ)..Δ, exp ((s - (u + t₁)) • F i) * G i * exp ((u + t₁) • F i)) = _
    rw [(LR.intervalIntegral_comp_comm hint').symm]
    refine intervalIntegral.integral_congr fun u _ => ?_
    change R i * (exp ((s - (u + t₁)) • F i) * G i * exp ((u + t₁) • F i)) =
      R i * exp ((s - t₂) • F i) * (exp ((Δ - u) • F i) * G i * exp (u • F i)) * exp (t₁ • F i)
    have h1 : (s - t₂) + (Δ - u) = s - (u + t₁) := by simp only [Δ]; ring
    have h2 : u + t₁ = u + t₁ := rfl
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (exp ((s - t₂) • F i)), ← mat_exp_add_smul, h1,
      mat_exp_add_smul (F i) u t₁]
  have hmul_bd : ∀ X : Mat d,
      ‖R i * exp ((s - t₂) • F i) * X * exp (t₁ • F i)‖ ≤ M_R * C_F ^ 2 * ‖X‖ := fun X => by
    calc _ ≤ ‖R i‖ * ‖exp ((s - t₂) • F i)‖ * ‖X‖ * ‖exp (t₁ • F i)‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
            ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ M_R * C_F * ‖X‖ * C_F := by
          gcongr
          · exact hA (s - t₂) hst₂
          · exact hA t₁ ht₁
      _ = M_R * C_F ^ 2 * ‖X‖ := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [show dwellActive i s t₁ t₂ z - U i s =
        R i * exp ((s - t₂) • F i) * (exp (Δ • (F i + z • G i)) - exp (Δ • F i)) * exp (t₁ • F i) by
        rw [dwellActive, hU_eq]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; rfl]
    exact (hmul_bd _).trans (by
      calc M_R * C_F ^ 2 * ‖exp (Δ • (F i + z • G i)) - exp (Δ • F i)‖
          ≤ M_R * C_F ^ 2 * (C_F ^ 2 * M_G * |z| * Δ * Real.exp (C_F * M_G * |z| * Δ)) :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ = c₁ * |z| * Δ * Real.exp (c₀ * |z| * Δ) := by simp only [c₀, c₁]; ring)
  · rw [hD_eq]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hΔ
      (f := fun u => exp ((Δ - u) • F i) * G i * exp (u • F i))
    have hmono : ∫ u in (0 : ℝ)..Δ, ‖exp ((Δ - u) • F i) * G i * exp (u • F i)‖ ≤
        ∫ _ in (0 : ℝ)..Δ, C_F ^ 2 * M_G := by
      refine intervalIntegral.integral_mono_on hΔ ?_ intervalIntegrable_const fun u hu => ?_
      · exact ((((continuous_mat_exp_smul (F i)).comp (continuous_const.sub continuous_id)).mul
          continuous_const).mul (continuous_mat_exp_smul (F i))).norm.intervalIntegrable 0 Δ
      · calc ‖exp ((Δ - u) • F i) * G i * exp (u • F i)‖
            ≤ ‖exp ((Δ - u) • F i)‖ * ‖G i‖ * ‖exp (u • F i)‖ :=
              (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
                (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
          _ ≤ C_F * M_G * C_F := by
              gcongr
              · exact hA (Δ - u) (sub_nonneg.mpr hu.2)
              · exact hA u hu.1
          _ = C_F ^ 2 * M_G := by ring
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact (hmul_bd _).trans (by
      calc M_R * C_F ^ 2 * _ ≤ M_R * C_F ^ 2 * (Δ * (C_F ^ 2 * M_G)) :=
            mul_le_mul_of_nonneg_left (hnorm.trans hmono) (by positivity)
        _ = c₁ * Δ := by simp only [c₁]; ring)
  · rw [show dwellActive i s t₁ t₂ z - U i s - z • dwellDeriv i s t₁ t₂ =
        R i * exp ((s - t₂) • F i) *
          (exp (Δ • (F i + z • G i)) - exp (Δ • F i) -
            z • ∫ u in (0 : ℝ)..Δ, exp ((Δ - u) • F i) * G i * exp (u • F i)) *
          exp (t₁ • F i) by
        rw [dwellActive, hU_eq, hD_eq]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]; rfl]
    exact (hmul_bd _).trans (by
      calc M_R * C_F ^ 2 * _
          ≤ M_R * C_F ^ 2 * (C_F ^ 3 * M_G ^ 2 * (|z| * Δ) ^ 2 * Real.exp (C_F * M_G * |z| * Δ)) :=
            mul_le_mul_of_nonneg_left hrem (by positivity)
        _ = c₂ * (|z| * Δ) ^ 2 * Real.exp (c₀ * |z| * Δ) := by simp only [c₀, c₂]; ring)

lemma hasDerivAt_dwellActive (i : Mode d) (s t₁ t₂ : ℝ) :
    HasDerivAt (dwellActive i s t₁ t₂) (dwellDeriv i s t₁ t₂) 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    rw [show dwellActive i s t₁ t₂ = fun _ => 0 from funext fun _ => Subsingleton.elim _ _,
      show dwellDeriv i s t₁ t₂ = 0 from Subsingleton.elim _ _]
    exact hasDerivAt_const (0 : ℝ) (0 : Mat 0)
  have _ : NeZero d := ⟨hd0⟩
  have h12_split : ∀ (z : ℝ), (dwellActive i s t₁ t₂ z - dwellActive i s t₁ t₂ 0 -
      z • dwellDeriv i s t₁ t₂) =
      R i * exp ((s - t₂) • F i) *
        (exp ((t₂ - t₁) • (F i + z • G i)) - exp ((t₂ - t₁) • F i) -
          z • ∫ u in (0 : ℝ)..(t₂ - t₁), exp (((t₂ - t₁) - u) • F i) * G i * exp (u • F i)) *
        exp (t₁ • F i) := by
    intro z
    have hD_eq : dwellDeriv i s t₁ t₂ =
        R i * exp ((s - t₂) • F i) *
          (∫ u in (0 : ℝ)..(t₂ - t₁), exp (((t₂ - t₁) - u) • F i) * G i * exp (u • F i)) *
          exp (t₁ • F i) := by
      unfold dwellDeriv
      let LL : Mat d →L[ℝ] Mat d :=
        ({ toFun := fun X => R i * exp ((s - t₂) • F i) * X * exp (t₁ • F i)
           map_add' := fun X Y => by simp [mul_add, add_mul]
           map_smul' := fun c X => by simp [mul_smul_comm, smul_mul_assoc] } :
          Mat d →ₗ[ℝ] Mat d).toContinuousLinearMap
      have hint : IntervalIntegrable (fun u => exp (((t₂ - t₁) - u) • F i) * G i * exp (u • F i))
          volume 0 (t₂ - t₁) :=
        ((((continuous_mat_exp_smul (F i)).comp (continuous_const.sub continuous_id)).mul
          continuous_const).mul (continuous_mat_exp_smul (F i))).intervalIntegrable 0 (t₂ - t₁)
      change R i * ∫ u in t₁..t₂, exp ((s - u) • F i) * G i * exp (u • F i) =
        LL (∫ u in (0 : ℝ)..(t₂ - t₁), exp (((t₂ - t₁) - u) • F i) * G i * exp (u • F i))
      rw [(LL.intervalIntegral_comp_comm hint).symm]
      have hshift := intervalIntegral.integral_comp_add_right
        (fun u => exp ((s - u) • F i) * G i * exp (u • F i)) t₁ (a := 0) (b := t₂ - t₁)
      simp only [zero_add, sub_add_cancel] at hshift
      rw [← hshift]
      let LR : Mat d →L[ℝ] Mat d :=
        ({ toFun := fun X => R i * X
           map_add' := fun X Y => mul_add _ X Y
           map_smul' := fun c X => mul_smul_comm c _ X } : Mat d →ₗ[ℝ] Mat d).toContinuousLinearMap
      have hint' : IntervalIntegrable
          (fun u => exp ((s - (u + t₁)) • F i) * G i * exp ((u + t₁) • F i)) volume 0 (t₂ - t₁) :=
        ((((continuous_mat_exp_smul (F i)).comp (continuous_const.sub (continuous_id.add continuous_const))).mul
          continuous_const).mul ((continuous_mat_exp_smul (F i)).comp (continuous_id.add continuous_const))).intervalIntegrable 0 (t₂ - t₁)
      change LR (∫ u in (0 : ℝ)..(t₂ - t₁), exp ((s - (u + t₁)) • F i) * G i * exp ((u + t₁) • F i)) = _
      rw [(LR.intervalIntegral_comp_comm hint').symm]
      refine intervalIntegral.integral_congr fun u _ => ?_
      change R i * (exp ((s - (u + t₁)) • F i) * G i * exp ((u + t₁) • F i)) =
        R i * exp ((s - t₂) • F i) * (exp ((t₂ - t₁ - u) • F i) * G i * exp (u • F i)) * exp (t₁ • F i)
      have h1 : (s - t₂) + (t₂ - t₁ - u) = s - (u + t₁) := by ring
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (exp ((s - t₂) • F i)), ← mat_exp_add_smul, h1,
        mat_exp_add_smul (F i) u t₁]
    simp only [dwellActive, zero_smul, add_zero, hD_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  -- Use `hasDerivAt_iff_tendsto_slope_zero` with the local bound on `[0, |Δ|]`
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  let C_loc := ‖R i‖ * ‖exp ((s - t₂) • F i)‖ * ‖exp (t₁ • F i)‖
  let Δ := t₂ - t₁
  have hbound : ∀ z : ℝ, |z| ≤ 1 →
      ‖dwellActive i s t₁ t₂ z - dwellActive i s t₁ t₂ 0 - z • dwellDeriv i s t₁ t₂‖ ≤
        C_loc * (Real.exp (|Δ| * ‖F i‖) ^ 3 * ‖G i‖ ^ 2 * Δ ^ 2 *
          Real.exp (Real.exp (|Δ| * ‖F i‖) * ‖G i‖ * |Δ|)) * |z| ^ 2 := by
    intro z hz
    -- Uniform bound on exp (u • F i) on uIcc 0 Δ
    let A := F i
    let B := G i
    let M_A := Real.exp (|Δ| * ‖A‖)
    have hA_loc : ∀ u ∈ Set.uIcc (0 : ℝ) Δ, ‖exp (u • A)‖ ≤ M_A := fun u hu => by
      have hu_abs : |u| ≤ |Δ| := by
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      exact (norm_exp_smul_le A u).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu_abs (norm_nonneg A)))
    have hdiff_loc : ∀ u ∈ Set.uIcc (0 : ℝ) Δ,
        ‖exp (u • (A + z • B)) - exp (u • A)‖ ≤
          M_A ^ 2 * ‖B‖ * |z| * |u| * Real.exp (M_A * ‖B‖ * |Δ|) := fun u hu => by
      let := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
      have hduh : exp (u • (A + z • B)) - exp (u • A) =
          ∫ v in (0 : ℝ)..u, exp ((u - v) • A) * (z • B) * exp (v • (A + z • B)) :=
        duhamel_left A (z • B) u
      have hu_abs : |u| ≤ |Δ| := by
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      have hpt : ∀ v ∈ Set.uIcc (0 : ℝ) u, ‖exp (v • (A + z • B))‖ ≤
          M_A * Real.exp (M_A * ‖B‖ * |Δ|) := fun v hv => by
        have hv_abs : |v| ≤ |Δ| := by
          rw [Set.mem_uIcc] at hv
          rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg h1]; exact h2.trans ((le_abs_self u).trans hu_abs)
          · rw [abs_of_nonpos h2]; linarith [neg_abs_le u]
        have hM_A1 : 1 ≤ M_A := Real.one_le_exp (by positivity)
        have h1 := norm_exp_smul_le (A + z • B) v
        refine h1.trans ?_
        have htri : ‖A + z • B‖ ≤ ‖A‖ + |z| * ‖B‖ := by
          calc ‖A + z • B‖ ≤ ‖A‖ + ‖z • B‖ := norm_add_le _ _
            _ = ‖A‖ + |z| * ‖B‖ := by rw [norm_smul, Real.norm_eq_abs]
        show Real.exp (|v| * ‖A + z • B‖) ≤ Real.exp (|Δ| * ‖A‖) * Real.exp (M_A * ‖B‖ * |Δ|)
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hmul : |v| * ‖A + z • B‖ ≤ |Δ| * (‖A‖ + ‖B‖) := by
          have : ‖A + z • B‖ ≤ ‖A‖ + ‖B‖ := htri.trans (by nlinarith [norm_nonneg B])
          exact mul_le_mul hv_abs this (norm_nonneg _) (abs_nonneg Δ)
        have hlog : |Δ| * ‖A‖ + |Δ| * ‖B‖ ≤ |Δ| * ‖A‖ + M_A * ‖B‖ * |Δ| := by
          have : 0 ≤ ‖B‖ * |Δ| := mul_nonneg (norm_nonneg B) (abs_nonneg Δ)
          have h2 : |Δ| * ‖B‖ ≤ M_A * ‖B‖ * |Δ| := by nlinarith [hM_A1]
          linarith
        linarith
      rw [hduh]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => by
        have hv' : v ∈ Set.uIcc (0 : ℝ) u := Set.uIoc_subset_uIcc hv
        have huv' : u - v ∈ Set.uIcc (0 : ℝ) Δ := by
          rw [Set.mem_uIcc] at hu
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Set.uIcc_of_le h1] at hv'; rw [Set.mem_uIcc]; left; constructor <;> linarith [hv'.1, hv'.2]
          · rw [Set.uIcc_of_ge h2] at hv'; rw [Set.mem_uIcc]; right; constructor <;> linarith [hv'.1, hv'.2]
        calc ‖exp ((u - v) • A) * (z • B) * exp (v • (A + z • B))‖
            ≤ ‖exp ((u - v) • A)‖ * ‖z • B‖ * ‖exp (v • (A + z • B))‖ :=
              (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
                (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
          _ ≤ M_A * (|z| * ‖B‖) * (M_A * Real.exp (M_A * ‖B‖ * |Δ|)) := by
              rw [norm_smul, Real.norm_eq_abs]
              gcongr
              · exact hA_loc (u - v) huv'
              · exact hpt v hv'
          _ = M_A ^ 2 * ‖B‖ * |z| * Real.exp (M_A * ‖B‖ * |Δ|) := by ring
      rw [sub_zero] at hnorm
      exact hnorm.trans (le_of_eq (by ring))
    have hsub_eq : exp (Δ • (A + z • B)) - exp (Δ • A) -
        z • ∫ u in (0 : ℝ)..Δ, exp ((Δ - u) • A) * B * exp (u • A) =
        z • ∫ u in (0 : ℝ)..Δ, exp ((Δ - u) • A) * B * (exp (u • (A + z • B)) - exp (u • A)) := by
      have hduh : exp (Δ • (A + z • B)) - exp (Δ • A) =
          z • ∫ u in (0 : ℝ)..Δ, exp ((Δ - u) • A) * B * exp (u • (A + z • B)) := by
        rw [duhamel_left A (z • B) Δ]
        have hpull : (fun u : ℝ => exp ((Δ - u) • A) * (z • B) * exp (u • (A + z • B))) =
            fun u : ℝ => z • (exp ((Δ - u) • A) * B * exp (u • (A + z • B))) := by
          ext u; simp
        rw [hpull, intervalIntegral.integral_smul]
      have hint1 : IntervalIntegrable
          (fun u : ℝ => exp ((Δ - u) • A) * B * exp (u • (A + z • B))) volume 0 Δ :=
        ((((continuous_mat_exp_smul A).comp (continuous_const.sub continuous_id)).mul
          continuous_const).mul (continuous_mat_exp_smul (A + z • B))).intervalIntegrable 0 Δ
      have hint2 : IntervalIntegrable
          (fun u : ℝ => exp ((Δ - u) • A) * B * exp (u • A)) volume 0 Δ :=
        ((((continuous_mat_exp_smul A).comp (continuous_const.sub continuous_id)).mul
          continuous_const).mul (continuous_mat_exp_smul A)).intervalIntegrable 0 Δ
      rw [hduh, ← smul_sub, ← intervalIntegral.integral_sub hint1 hint2]
      congr 1; exact intervalIntegral.integral_congr fun u _ => by rw [← mul_sub]
    rw [h12_split z]
    calc ‖R i * exp ((s - t₂) • F i) *
            (exp (Δ • (A + z • B)) - exp (Δ • A) -
              z • ∫ u in (0 : ℝ)..Δ, exp ((Δ - u) • A) * B * exp (u • A)) *
            exp (t₁ • F i)‖
        ≤ C_loc * ‖exp (Δ • (A + z • B)) - exp (Δ • A) -
            z • ∫ u in (0 : ℝ)..Δ, exp ((Δ - u) • A) * B * exp (u • A)‖ := by
          calc _ ≤ ‖R i‖ * ‖exp ((s - t₂) • F i)‖ * ‖_‖ * ‖exp (t₁ • F i)‖ :=
                (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
                  ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
                    (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _))
            _ = C_loc * ‖_‖ := by simp only [C_loc]; ring
      _ ≤ C_loc * (M_A ^ 3 * ‖B‖ ^ 2 * Δ ^ 2 * Real.exp (M_A * ‖B‖ * |Δ|) * |z| ^ 2) := by
          gcongr
          rw [hsub_eq, norm_smul, Real.norm_eq_abs]
          have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Δ)
            (f := fun u => exp ((Δ - u) • A) * B * (exp (u • (A + z • B)) - exp (u • A)))
            (C := M_A ^ 3 * ‖B‖ ^ 2 * |z| * |Δ| * Real.exp (M_A * ‖B‖ * |Δ|))
            fun u hu => by
              have hu' : u ∈ Set.uIcc (0 : ℝ) Δ := Set.Ioc_subset_Icc_self hu
              have hdu' : Δ - u ∈ Set.uIcc (0 : ℝ) Δ := by
                rw [Set.mem_uIcc] at hu' ⊢
                rcases hu' with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left; constructor <;> linarith
                · right; constructor <;> linarith
              have hu_abs : |u| ≤ |Δ| := by
                rw [Set.mem_uIcc] at hu'
                rcases hu' with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
                · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
              calc ‖exp ((Δ - u) • A) * B * (exp (u • (A + z • B)) - exp (u • A))‖
                  ≤ ‖exp ((Δ - u) • A)‖ * ‖B‖ * ‖exp (u • (A + z • B)) - exp (u • A)‖ :=
                    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
                      (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
                _ ≤ M_A * ‖B‖ * (M_A ^ 2 * ‖B‖ * |z| * |u| * Real.exp (M_A * ‖B‖ * |Δ|)) := by
                    gcongr
                    · exact hA_loc (Δ - u) hdu'
                    · exact hdiff_loc u hu'
                _ ≤ M_A * ‖B‖ * (M_A ^ 2 * ‖B‖ * |z| * |Δ| * Real.exp (M_A * ‖B‖ * |Δ|)) := by
                    gcongr
                _ = M_A ^ 3 * ‖B‖ ^ 2 * |z| * |Δ| * Real.exp (M_A * ‖B‖ * |Δ|) := by ring
          rw [sub_zero] at hn
          calc |z| * _ ≤ |z| * (M_A ^ 3 * ‖B‖ ^ 2 * |z| * |Δ| * Real.exp (M_A * ‖B‖ * |Δ|) * |Δ|) := by
                gcongr
            _ = M_A ^ 3 * ‖B‖ ^ 2 * |Δ| ^ 2 * Real.exp (M_A * ‖B‖ * |Δ|) * |z| ^ 2 := by ring
            _ = M_A ^ 3 * ‖B‖ ^ 2 * Δ ^ 2 * Real.exp (M_A * ‖B‖ * |Δ|) * |z| ^ 2 := by
                rw [sq_abs]
      _ = _ := by ring
  let K_loc := C_loc * (Real.exp (|Δ| * ‖F i‖) ^ 3 * ‖G i‖ ^ 2 * Δ ^ 2 *
    Real.exp (Real.exp (|Δ| * ‖F i‖) * ‖G i‖ * |Δ|))
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  have hK_nn : 0 ≤ K_loc := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < min 1 (ε / (K_loc + 1)) by positivity)] with z hz
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
  have hz1 : |z| ≤ 1 := (hz.trans_le (min_le_left _ _)).le
  have hz2 : |z| < ε / (K_loc + 1) := hz.trans_le (min_le_right _ _)
  rw [zero_add, Real.norm_eq_abs]
  calc ‖dwellActive i s t₁ t₂ z - dwellActive i s t₁ t₂ 0 - z • dwellDeriv i s t₁ t₂‖
      ≤ K_loc * |z| ^ 2 := hbound z hz1
    _ = (K_loc * |z|) * |z| := by ring
    _ ≤ ε * |z| := mul_le_mul_of_nonneg_right (by
        have hm := mul_lt_mul_of_pos_left hz2 (by positivity : 0 < K_loc + 1)
        rw [mul_div_cancel₀ _ (by positivity)] at hm
        nlinarith [abs_nonneg z]) (abs_nonneg z)

/-! ### Active words and prefix-telescoping Lemma 4.4 -/

/-- A dwell with an active perturbation subinterval `[t₁, t₂] ⊆ [0, s]`. -/
abbrev ActiveDwell (K : Set (Mode d)) := K × Set.Ioi (0 : ℝ) × ℝ × ℝ

/-- Valid active dwell condition: `0 ≤ t₁ ≤ t₂ ≤ s`. -/
def ActiveDwell.Valid (a : ActiveDwell K) : Prop :=
  0 ≤ a.2.2.1 ∧ a.2.2.1 ≤ a.2.2.2 ∧ a.2.2.2 ≤ a.2.1.val

/-- Active perturbation length of a dwell. -/
def ActiveDwell.activeLen (a : ActiveDwell K) : ℝ := a.2.2.2 - a.2.2.1

/-- Total active perturbation length of an active word. -/
def activeTotal (aw : List (ActiveDwell K)) : ℝ :=
  (aw.map ActiveDwell.activeLen).sum

/-- Matrix product of an active word (chronological head-first, same convention as `product`). -/
def activeProduct (aw : List (ActiveDwell K)) (z : ℝ) : Mat d :=
  (aw.reverse.map fun a => dwellActive a.1.val a.2.1.val a.2.2.1 a.2.2.2 z).prod

/-- First derivative of `activeProduct aw` at `z = 0`. -/
def activeDeriv (aw : List (ActiveDwell K)) : Mat d :=
  match aw with
  | [] => 0
  | a :: rest =>
      activeProduct rest 0 * dwellDeriv a.1.val a.2.1.val a.2.2.1 a.2.2.2 +
      activeDeriv rest * U a.1.val a.2.1.val

/-- Underlying unperturbed `Word K` of an active word. -/
def ActiveDwell.toWord (aw : List (ActiveDwell K)) : Word K :=
  aw.map fun a => (a.1, a.2.1)

/-- Lift a `Word K` to a fully active word (`t₁ = 0, t₂ = s`). -/
def wordToActive (w : Word K) : List (ActiveDwell K) :=
  w.map fun a => (a.1, a.2, 0, a.2.val)

@[simp] lemma activeProduct_nil (z : ℝ) : activeProduct ([] : List (ActiveDwell K)) z = 1 := by
  simp [activeProduct]

lemma activeProduct_cons (a : ActiveDwell K) (rest : List (ActiveDwell K)) (z : ℝ) :
    activeProduct (a :: rest) z =
      activeProduct rest z * dwellActive a.1.val a.2.1.val a.2.2.1 a.2.2.2 z := by
  simp [activeProduct, List.reverse_cons]

lemma activeProduct_append (aw₁ aw₂ : List (ActiveDwell K)) (z : ℝ) :
    activeProduct (aw₁ ++ aw₂) z = activeProduct aw₂ z * activeProduct aw₁ z := by
  simp [activeProduct, List.reverse_append]

lemma activeProduct_zero_eq (aw : List (ActiveDwell K)) :
    activeProduct aw 0 = Yword (ActiveDwell.toWord aw) 0 := by
  induction aw with
  | nil => simp [activeProduct, ActiveDwell.toWord, Yword]
  | cons a rest ih =>
    rw [activeProduct_cons, dwellActive_zero, ih]
    simp [ActiveDwell.toWord, Yword, product_cons, U]

lemma activeProduct_wordToActive (w : Word K) (z : ℝ) :
    activeProduct (wordToActive w) z = Yword w z := by
  induction w with
  | nil => simp [wordToActive, activeProduct, Yword]
  | cons a rest ih =>
    rw [show wordToActive (a :: rest) = (a.1, a.2, 0, a.2.val) :: wordToActive rest from rfl,
      activeProduct_cons, dwellActive_full, ih]
    simp [Yword, product_cons]

lemma activeTotal_wordToActive (w : Word K) :
    activeTotal (wordToActive w) = duration w := by
  induction w with
  | nil => simp [wordToActive, activeTotal, duration]
  | cons a rest ih =>
    simp [wordToActive, activeTotal, ActiveDwell.activeLen, duration] at ih ⊢
    linarith

lemma activeTotal_nonneg {aw : List (ActiveDwell K)} (hv : ∀ a ∈ aw, a.Valid) :
    0 ≤ activeTotal aw :=
  List.sum_nonneg fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact sub_nonneg.mpr (hv a ha).2.1

lemma activeProduct_mem_transferAlgebra (aw : List (ActiveDwell K)) (z : ℝ) :
    activeProduct aw z ∈ transferAlgebra K := by
  induction aw with
  | nil => rw [activeProduct_nil]; exact (transferAlgebra K).one_mem
  | cons a rest ih =>
    rw [activeProduct_cons]
    exact (transferAlgebra K).mul_mem ih
      (dwellActive_mem_transferAlgebra a.1.property _ _ _ z)

lemma activeDeriv_mem_transferAlgebra (aw : List (ActiveDwell K)) :
    activeDeriv aw ∈ transferAlgebra K := by
  induction aw with
  | nil => exact (transferAlgebra K).zero_mem
  | cons a rest ih =>
    exact (transferAlgebra K).add_mem
      ((transferAlgebra K).mul_mem (activeProduct_mem_transferAlgebra rest 0)
        (dwellDeriv_mem_transferAlgebra a.1.property _ _ _))
      ((transferAlgebra K).mul_mem ih (U_mem_transferAlgebra a.1.property _))

lemma hasDerivAt_activeProduct (aw : List (ActiveDwell K)) :
    HasDerivAt (activeProduct aw) (activeDeriv aw) 0 := by
  induction aw with
  | nil =>
    have h1 : activeProduct ([] : List (ActiveDwell K)) = fun _ => (1 : Mat d) := rfl
    rw [h1, activeDeriv]
    exact hasDerivAt_const (0 : ℝ) (1 : Mat d)
  | cons a rest ih =>
    have heq : activeProduct (a :: rest) =
        fun z => activeProduct rest z * dwellActive a.1.val a.2.1.val a.2.2.1 a.2.2.2 z :=
      funext fun z => activeProduct_cons a rest z
    rw [heq, activeDeriv]
    have hd := hasDerivAt_dwellActive a.1.val a.2.1.val a.2.2.1 a.2.2.2
    have hmul : HasDerivAt
        (fun z => activeProduct rest z * dwellActive a.1.val a.2.1.val a.2.2.1 a.2.2.2 z)
        (activeDeriv rest * dwellActive a.1.val a.2.1.val a.2.2.1 a.2.2.2 0 +
          activeProduct rest 0 * dwellDeriv a.1.val a.2.1.val a.2.2.1 a.2.2.2) 0 :=
      ih.mul hd
    simpa [dwellActive_zero, add_comm] using hmul

lemma activeDeriv_wordToActive (w : Word K) :
    activeDeriv (wordToActive w) = variation w := by
  have h1 := hasDerivAt_activeProduct (wordToActive w)
  rw [show activeProduct (wordToActive w) = Yword w from funext (activeProduct_wordToActive w)] at h1
  exact h1.deriv.symm

/-- Elementary inequality `a * exp b ≤ exp (a + b) - 1` for `a, b ≥ 0`. -/
private lemma mul_exp_le_exp_add_sub_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.exp b ≤ Real.exp (a + b) - 1 := by
  have h1 : a ≤ Real.exp a - 1 := by linarith [Real.add_one_le_exp a]
  have h2 : 1 ≤ Real.exp b := Real.one_le_exp hb
  rw [Real.exp_add]
  nlinarith

/-- Elementary inequality `exp x - 1 ≤ x * exp x` for `x ≥ 0`. -/
private lemma exp_sub_one_le_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hm := mul_le_mul_of_nonneg_right h hpos.le
  rw [inv_mul_cancel₀ hpos.ne'] at hm
  nlinarith

private lemma ring_second_order_split {R : Type*} [Ring R] [Module ℝ R]
    [IsScalarTower ℝ R R] [SMulCommClass ℝ R R] (s az a0 ad pz p0 dp : R) (z : ℝ) :
    s * (az * pz - a0 * p0 - z • (ad * p0 + a0 * dp)) =
      s * (az - a0 - z • ad) * pz +
      s * (z • ad) * (pz - p0) +
      (s * a0) * (pz - p0 - z • dp) := by
  simp only [mul_sub, sub_mul, smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  abel

private lemma add_swap_mid {R : Type*} [AddCommMonoid R] (x y z : R) :
    x + (y + z) = y + (x + z) := by
  rw [← add_assoc, add_comm x y, add_assoc]

private lemma activeDeriv_append_singleton {K : Set (Mode d)} (pre : List (ActiveDwell K))
    (a : ActiveDwell K) :
    activeDeriv (pre ++ [a]) =
      dwellDeriv a.1.val a.2.1.val a.2.2.1 a.2.2.2 * activeProduct pre 0 +
      dwellActive a.1.val a.2.1.val a.2.2.1 a.2.2.2 0 * activeDeriv pre := by
  induction pre with
  | nil => simp [activeDeriv, activeProduct, dwellActive_zero]
  | cons b rest ihr =>
    simp only [List.cons_append, activeDeriv, activeProduct_cons, activeProduct_append,
      show activeProduct [a] 0 = dwellActive a.1.val a.2.1.val a.2.2.1 a.2.2.2 0 by
        simp [activeProduct]] at ihr ⊢
    rw [ihr]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, dwellActive_zero]
    exact add_swap_mid _ _ _

private lemma expand_active_Da0_mem {K : Set (Mode d)} {V : Factor d}
    (hInv : Factor.Invariant K V) (a : ActiveDwell K) :
    V.induced hInv (dwellActive_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2 0) ∈
      quotientFast K V :=
  subset_closure ⟨[(a.1, a.2.1)], fun y => by
    obtain ⟨z', hz', hqz'⟩ := Factor.induces_induced hInv
      (dwellActive_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2 0) y
    refine ⟨z', hz'.trans ?_, hqz'⟩
    refine congrArg (fun M => act M y.val) ?_
    have hd0 : R a.1.val * exp ((a.2.1.val - a.2.2.2) • F a.1.val) *
        exp ((a.2.2.2 - a.2.2.1) • (F a.1.val + (0 : ℝ) • G a.1.val)) *
        exp (a.2.2.1 • F a.1.val) = dwellActive a.1.val a.2.1.val a.2.2.1 a.2.2.2 0 := rfl
    calc R a.1.val * exp ((a.2.1.val - a.2.2.2) • F a.1.val) *
          exp ((a.2.2.2 - a.2.2.1) • (F a.1.val + (0 : ℝ) • G a.1.val)) *
          exp (a.2.2.1 • F a.1.val)
        = dwellActive a.1.val a.2.1.val a.2.2.1 a.2.2.2 0 := hd0
      _ = U a.1.val a.2.1.val := dwellActive_zero _ _ _ _
      _ = Yword [(a.1, a.2.1)] 0 := by simp [Yword, U]⟩

private lemma expand_active_P_append {K : Set (Mode d)} {V : Factor d}
    (hInv : Factor.Invariant K V) (pre : List (ActiveDwell K)) (a : ActiveDwell K) (z : ℝ) :
    V.induced hInv (activeProduct_mem_transferAlgebra (pre ++ [a]) z) =
      V.induced hInv (dwellActive_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2 z) *
        V.induced hInv (activeProduct_mem_transferAlgebra pre z) :=
  Factor.induces_unique (Factor.induces_induced hInv _) (by
    have h := Factor.induces_mul
      (Factor.induces_induced hInv
        (dwellActive_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2 z))
      (Factor.induces_induced hInv (activeProduct_mem_transferAlgebra pre z))
    have hmat : activeProduct (pre ++ [a]) z =
        dwellActive a.1.val a.2.1.val a.2.2.1 a.2.2.2 z * activeProduct pre z := by
      rw [activeProduct_append]; simp [activeProduct]
    dsimp only [dwellActive] at hmat
    rwa [← hmat] at h)

private lemma expand_active_D_append {K : Set (Mode d)} {V : Factor d}
    (hInv : Factor.Invariant K V) (pre : List (ActiveDwell K)) (a : ActiveDwell K) :
    V.induced hInv (activeDeriv_mem_transferAlgebra (pre ++ [a])) =
      V.induced hInv (dwellDeriv_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2) *
        V.induced hInv (activeProduct_mem_transferAlgebra pre 0) +
      V.induced hInv (dwellActive_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2 0) *
        V.induced hInv (activeDeriv_mem_transferAlgebra pre) :=
  Factor.induces_unique (Factor.induces_induced hInv _) (by
    have hD_eq := activeDeriv_append_singleton pre a
    have h := Factor.induces_add
      (Factor.induces_mul
        (Factor.induces_induced hInv
          (dwellDeriv_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2))
        (Factor.induces_induced hInv (activeProduct_mem_transferAlgebra pre 0)))
      (Factor.induces_mul
        (Factor.induces_induced hInv
          (dwellActive_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2 0))
        (Factor.induces_induced hInv (activeDeriv_mem_transferAlgebra pre)))
    dsimp only [dwellDeriv, dwellActive] at hD_eq
    rwa [← hD_eq] at h)

private lemma expand_active_P0_bd {K : Set (Mode d)} {V : Factor d}
    (hInv : Factor.Invariant K V) {CV : ℝ}
    (hCV : ∀ T ∈ quotientFast K V, Factor.opNorm T ≤ CV) (aw : List (ActiveDwell K)) :
    Factor.opNorm (V.induced hInv (activeProduct_mem_transferAlgebra aw 0)) ≤ CV := by
  have hmem : V.induced hInv (activeProduct_mem_transferAlgebra aw 0) ∈ quotientFast K V :=
    subset_closure ⟨ActiveDwell.toWord aw, fun y => by
      obtain ⟨z, hz, hqz⟩ := Factor.induces_induced hInv (activeProduct_mem_transferAlgebra aw 0) y
      exact ⟨z, hz.trans (by rw [← activeProduct_zero_eq]), hqz⟩⟩
  exact hCV _ hmem

private lemma abstract_tri {R : Type*} [AddCommGroup R] {n : R → ℝ}
    (hn_add : ∀ x y, n (x + y) ≤ n x + n y)
    (a b : R) {x y : ℝ} (h1 : n (a - b) ≤ x) (h2 : n b ≤ y) :
    n a ≤ x + y := by
  have h := hn_add (a - b) b
  rw [sub_add_cancel] at h
  linarith

private lemma abstract_tel_step {R : Type*} [Ring R] {n : R → ℝ}
    (hn_add : ∀ x y, n (x + y) ≤ n x + n y)
    (hn_mul : ∀ x y, n (x * y) ≤ n x * n y)
    (hn_nn : ∀ x, 0 ≤ n x)
    (suf Da_z Da_0 Ppre_z Ppre_0 : R)
    {CV c₀ c₁ K₁ z len tot : ℝ}
    (hK₁ : K₁ = CV * c₁ + c₀) (hCV : 0 ≤ CV) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hlen : 0 ≤ len)
    (hsuf : n suf ≤ CV)
    (hDa : n (Da_z - Da_0) ≤ c₁ * |z| * len * Real.exp (c₀ * (|z| * len)))
    (hP : n Ppre_z ≤ CV * Real.exp (K₁ * (|z| * tot)))
    (hpart2 : n ((suf * Da_0) * (Ppre_z - Ppre_0)) ≤ CV * (Real.exp (K₁ * (|z| * tot)) - 1)) :
    n (suf * (Da_z * Ppre_z - Da_0 * Ppre_0)) ≤
      CV * (Real.exp (K₁ * (|z| * (tot + len))) - 1) := by
  have hsplit : suf * (Da_z * Ppre_z - Da_0 * Ppre_0) =
      suf * (Da_z - Da_0) * Ppre_z + (suf * Da_0) * (Ppre_z - Ppre_0) := by
    simp [mul_sub, sub_mul, mul_assoc]
  rw [hsplit]
  have hmul_exp := mul_exp_le_exp_add_sub_one (a := CV * c₁ * (|z| * len))
    (b := c₀ * (|z| * len)) (by positivity) (by positivity)
  have heq_ab : CV * c₁ * (|z| * len) + c₀ * (|z| * len) = K₁ * (|z| * len) := by
    rw [hK₁]; ring
  rw [heq_ab] at hmul_exp
  have hpart1 : n (suf * (Da_z - Da_0) * Ppre_z) ≤
      CV * (Real.exp (K₁ * (|z| * len)) - 1) * Real.exp (K₁ * (|z| * tot)) :=
    calc n (suf * (Da_z - Da_0) * Ppre_z)
        ≤ n suf * n (Da_z - Da_0) * n Ppre_z :=
          (hn_mul _ _).trans (mul_le_mul_of_nonneg_right (hn_mul _ _) (hn_nn _))
      _ ≤ CV * (c₁ * |z| * len * Real.exp (c₀ * (|z| * len))) *
          (CV * Real.exp (K₁ * (|z| * tot))) :=
          mul_le_mul (mul_le_mul hsuf hDa (hn_nn _) hCV) hP (hn_nn _) (by positivity)
      _ = CV * (CV * c₁ * (|z| * len) * Real.exp (c₀ * (|z| * len))) *
          Real.exp (K₁ * (|z| * tot)) := by ring
      _ ≤ CV * (Real.exp (K₁ * (|z| * len)) - 1) *
          Real.exp (K₁ * (|z| * tot)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmul_exp hCV) (Real.exp_pos _).le
  rw [mul_add, mul_add, Real.exp_add]
  exact (hn_add _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by ring))

private lemma abstract_rem_step {R : Type*} [Ring R] {n : R → ℝ}
    (sm : ℝ → R → R)
    (hn_add : ∀ x y, n (x + y) ≤ n x + n y)
    (hn_mul : ∀ x y, n (x * y) ≤ n x * n y)
    (hn_smul : ∀ (c : ℝ) x, n (sm c x) = |c| * n x)
    (hn_nn : ∀ x, 0 ≤ n x)
    (hsm_add : ∀ (c : ℝ) (x y : R), sm c (x + y) = sm c x + sm c y)
    (hsm_sub : ∀ (c : ℝ) (x y : R), sm c (x - y) = sm c x - sm c y)
    (hsm1 : ∀ (c : ℝ) (x y : R), x * sm c y = sm c (x * y))
    (hsm2 : ∀ (c : ℝ) (x y : R), sm c x * y = sm c (x * y))
    (suf Da_z Da_0 Da_d Ppre_z Ppre_0 Dpre : R)
    {CV c₀ c₁ c₂ K₁ z len tot : ℝ}
    (hK₁ : K₁ = CV * c₁ + c₀) (hCV : 0 ≤ CV) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hlen : 0 ≤ len) (htot : 0 ≤ tot)
    (hsuf : n suf ≤ CV)
    (hDa_rem : n (Da_z - Da_0 - sm z Da_d) ≤ c₂ * (|z| * len) ^ 2 * Real.exp (c₀ * (|z| * len)))
    (hDa_d : n Da_d ≤ c₁ * len)
    (hdiff_pre : n (Ppre_z - Ppre_0) ≤ CV * K₁ * (|z| * tot) * Real.exp (K₁ * (|z| * tot)))
    (hPpre_z : n Ppre_z ≤ CV * Real.exp (K₁ * (|z| * tot)))
    (hpart3 : n ((suf * Da_0) * (Ppre_z - Ppre_0 - sm z Dpre)) ≤
      CV ^ 2 * (c₂ + c₁ * K₁) * (|z| * tot) ^ 2 * Real.exp (K₁ * (|z| * tot))) :
    n (suf * (Da_z * Ppre_z - Da_0 * Ppre_0 - sm z (Da_d * Ppre_0 + Da_0 * Dpre))) ≤
      CV ^ 2 * (c₂ + c₁ * K₁) * (|z| * (tot + len)) ^ 2 * Real.exp (K₁ * (|z| * (tot + len))) := by
  have hsplit : suf * (Da_z * Ppre_z - Da_0 * Ppre_0 - sm z (Da_d * Ppre_0 + Da_0 * Dpre)) =
      suf * (Da_z - Da_0 - sm z Da_d) * Ppre_z +
      suf * sm z Da_d * (Ppre_z - Ppre_0) +
      (suf * Da_0) * (Ppre_z - Ppre_0 - sm z Dpre) := by
    simp only [mul_sub, sub_mul, hsm_add, hsm_sub, mul_add, hsm1, hsm2, mul_assoc]
    abel
  rw [hsplit]
  have hK₁_nn : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hc0_le : c₀ ≤ K₁ := by rw [hK₁]; linarith [show 0 ≤ CV * c₁ by positivity]
  have hE_tot : Real.exp (K₁ * (|z| * tot)) * Real.exp (K₁ * (|z| * len)) =
      Real.exp (K₁ * (|z| * (tot + len))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE_mono : Real.exp (c₀ * (|z| * len)) ≤ Real.exp (K₁ * (|z| * len)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (abs_nonneg z) hlen])
  have hE_pre_mono : Real.exp (K₁ * (|z| * tot)) ≤ Real.exp (K₁ * (|z| * (tot + len))) := by
    rw [← hE_tot]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (by positivity))
  have hp1 : n (suf * (Da_z - Da_0 - sm z Da_d) * Ppre_z) ≤
      CV ^ 2 * c₂ * (|z| * len) ^ 2 * Real.exp (K₁ * (|z| * (tot + len))) :=
    calc n (suf * (Da_z - Da_0 - sm z Da_d) * Ppre_z)
        ≤ n suf * n (Da_z - Da_0 - sm z Da_d) * n Ppre_z :=
          (hn_mul _ _).trans (mul_le_mul_of_nonneg_right (hn_mul _ _) (hn_nn _))
      _ ≤ CV * (c₂ * (|z| * len) ^ 2 * Real.exp (c₀ * (|z| * len))) *
          (CV * Real.exp (K₁ * (|z| * tot))) :=
          mul_le_mul (mul_le_mul hsuf hDa_rem (hn_nn _) hCV) hPpre_z (hn_nn _) (by positivity)
      _ ≤ CV * (c₂ * (|z| * len) ^ 2 * Real.exp (K₁ * (|z| * len))) *
          (CV * Real.exp (K₁ * (|z| * tot))) := by gcongr
      _ = CV ^ 2 * c₂ * (|z| * len) ^ 2 *
          (Real.exp (K₁ * (|z| * tot)) * Real.exp (K₁ * (|z| * len))) := by ring
      _ = _ := by rw [hE_tot]
  have hp2 : n (suf * sm z Da_d * (Ppre_z - Ppre_0)) ≤
      CV ^ 2 * (c₁ * K₁) * (|z| * len) * (|z| * tot) * Real.exp (K₁ * (|z| * (tot + len))) :=
    calc n (suf * sm z Da_d * (Ppre_z - Ppre_0))
        ≤ n suf * n (sm z Da_d) * n (Ppre_z - Ppre_0) :=
          (hn_mul _ _).trans (mul_le_mul_of_nonneg_right (hn_mul _ _) (hn_nn _))
      _ ≤ CV * (|z| * (c₁ * len)) *
          (CV * K₁ * (|z| * tot) * Real.exp (K₁ * (|z| * tot))) :=
          mul_le_mul
            (mul_le_mul hsuf (by rw [hn_smul]; exact mul_le_mul_of_nonneg_left hDa_d (abs_nonneg z))
              (hn_nn _) hCV)
            hdiff_pre (hn_nn _) (by positivity)
      _ ≤ CV * (|z| * (c₁ * len)) *
          (CV * K₁ * (|z| * tot) * Real.exp (K₁ * (|z| * (tot + len)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hE_pre_mono (by positivity))
            (by positivity)
      _ = _ := by ring
  have hp3 : n ((suf * Da_0) * (Ppre_z - Ppre_0 - sm z Dpre)) ≤
      CV ^ 2 * (c₂ + c₁ * K₁) * (|z| * tot) ^ 2 * Real.exp (K₁ * (|z| * (tot + len))) :=
    hpart3.trans (by gcongr)
  have ht12 := hn_add
    (suf * (Da_z - Da_0 - sm z Da_d) * Ppre_z + suf * sm z Da_d * (Ppre_z - Ppre_0))
    ((suf * Da_0) * (Ppre_z - Ppre_0 - sm z Dpre))
  have ht1 := hn_add
    (suf * (Da_z - Da_0 - sm z Da_d) * Ppre_z) (suf * sm z Da_d * (Ppre_z - Ppre_0))
  have hsq_eq : (|z| * (tot + len)) ^ 2 =
      (|z| * tot) ^ 2 + 2 * (|z| * len) * (|z| * tot) + (|z| * len) ^ 2 := by ring
  have hpoly : CV ^ 2 * c₂ * (|z| * len) ^ 2 +
      CV ^ 2 * (c₁ * K₁) * (|z| * len) * (|z| * tot) +
      CV ^ 2 * (c₂ + c₁ * K₁) * (|z| * tot) ^ 2 ≤
      CV ^ 2 * (c₂ + c₁ * K₁) * (|z| * (tot + len)) ^ 2 := by
    rw [hsq_eq]
    have hnn1 : 0 ≤ CV ^ 2 * c₁ * K₁ * (|z| * len) ^ 2 := by positivity
    have hnn2 : 0 ≤ CV ^ 2 * (2 * c₂ + c₁ * K₁) * (|z| * len) * (|z| * tot) := by positivity
    linarith
  have hsum_le :
      CV ^ 2 * c₂ * (|z| * len) ^ 2 * Real.exp (K₁ * (|z| * (tot + len))) +
      CV ^ 2 * (c₁ * K₁) * (|z| * len) * (|z| * tot) * Real.exp (K₁ * (|z| * (tot + len))) +
      CV ^ 2 * (c₂ + c₁ * K₁) * (|z| * tot) ^ 2 * Real.exp (K₁ * (|z| * (tot + len))) ≤
      CV ^ 2 * (c₂ + c₁ * K₁) * (|z| * (tot + len)) ^ 2 * Real.exp (K₁ * (|z| * (tot + len))) := by
    calc _ = (CV ^ 2 * c₂ * (|z| * len) ^ 2 +
              CV ^ 2 * (c₁ * K₁) * (|z| * len) * (|z| * tot) +
              CV ^ 2 * (c₂ + c₁ * K₁) * (|z| * tot) ^ 2) *
              Real.exp (K₁ * (|z| * (tot + len))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
  linarith

private lemma induced_activeProduct_nil_sub {K : Set (Mode d)} {V : Factor d}
    (hInv : Factor.Invariant K V) (z : ℝ) :
    V.induced hInv (activeProduct_mem_transferAlgebra [] z) -
      V.induced hInv (activeProduct_mem_transferAlgebra [] 0) = 0 := by
  have h1 : V.induced hInv (activeProduct_mem_transferAlgebra [] z) = 1 :=
    Factor.induces_unique (Factor.induces_induced hInv _) Factor.induces_one
  have h2 : V.induced hInv (activeProduct_mem_transferAlgebra [] 0) = 1 :=
    Factor.induces_unique (Factor.induces_induced hInv _) Factor.induces_one
  rw [h1, h2, sub_self]

private lemma expand_active_tel {K : Set (Mode d)} {V : Factor d}
    (hInv : Factor.Invariant K V)
    {CV CF MR MG : ℝ} (hCV1 : 1 ≤ CV) (hCF : 1 ≤ CF) (hMR : 1 ≤ MR) (hMG : 1 ≤ MG)
    (hCV : ∀ T ∈ quotientFast K V, Factor.opNorm T ≤ CV)
    (hCF_bd : ∀ i ∈ K, ∀ s : ℝ, 0 ≤ s → ‖exp (s • F i)‖ ≤ CF)
    (hMR_bd : ∀ i ∈ K, ‖R i‖ ≤ MR)
    (hMG_bd : ∀ i ∈ K, ‖G i‖ ≤ MG)
    (aw : List (ActiveDwell K)) (hv : ∀ a ∈ aw, a.Valid) (z : ℝ)
    (suf : V.Op) (hsuf : suf ∈ quotientFast K V) :
    Factor.opNorm (suf * (V.induced hInv (activeProduct_mem_transferAlgebra aw z) -
      V.induced hInv (activeProduct_mem_transferAlgebra aw 0))) ≤
      CV * (Real.exp ((CV * (MR * CF ^ 4 * MG) + CF * MG) * (|z| * activeTotal aw)) - 1) := by
  induction aw using List.reverseRecOn generalizing suf with
  | nil =>
    rw [induced_activeProduct_nil_sub hInv z, mul_zero, Factor.opNorm_zero]
    simp [activeTotal]
  | append_singleton pre a ih =>
    have hvpre : ∀ b ∈ pre, b.Valid := fun b hb => hv b (List.mem_append_left _ hb)
    have hva : a.Valid := hv a (List.mem_append_right _ (List.mem_singleton_self _))
    have hDa_0_mem := expand_active_Da0_mem hInv a
    rw [expand_active_P_append hInv pre a z, expand_active_P_append hInv pre a 0]
    have htot : activeTotal (pre ++ [a]) = activeTotal pre + a.activeLen := by simp [activeTotal]
    rw [htot]
    have hpart2 := ih hvpre (suf * V.induced hInv
      (dwellActive_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2 0))
      (mul_mem_quotientFast V hsuf hDa_0_mem)
    have hPpre_z_le : Factor.opNorm (V.induced hInv (activeProduct_mem_transferAlgebra pre z)) ≤
        CV * Real.exp ((CV * (MR * CF ^ 4 * MG) + CF * MG) * (|z| * activeTotal pre)) := by
      have h1 := ih hvpre 1 (one_mem_quotientFast V)
      rw [one_mul] at h1
      have h := abstract_tri Factor.opNorm_add_le _ _ h1 (expand_active_P0_bd hInv hCV pre)
      linarith
    have ⟨hd_diff, _, _⟩ := dwellActive_estimates hCF hMR hMG
      (hCF_bd a.1.val a.1.property) (hMR_bd a.1.val a.1.property) (hMG_bd a.1.val a.1.property)
      hva.1 hva.2.1 hva.2.2 z
    have hDa_diff : Factor.opNorm
        (V.induced hInv (dwellActive_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2 z) -
         V.induced hInv (dwellActive_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2 0)) ≤
        (MR * CF ^ 4 * MG) * |z| * a.activeLen * Real.exp ((CF * MG) * (|z| * a.activeLen)) :=
      (Factor.norm_le_of_induces (Factor.induces_sub
        (Factor.induces_induced hInv _) (Factor.induces_induced hInv _))).trans
        (by
          change ‖dwellActive a.1.val a.2.1.val a.2.2.1 a.2.2.2 z -
            dwellActive a.1.val a.2.1.val a.2.2.1 a.2.2.2 0‖ ≤ _
          rw [dwellActive_zero, ← mul_assoc (CF * MG)]
          exact hd_diff)
    exact abstract_tel_step Factor.opNorm_add_le Factor.opNorm_mul_le Factor.opNorm_nonneg
      suf _ _ _ _ rfl (by linarith) (by positivity) (by positivity) (sub_nonneg.mpr hva.2.1)
      (hCV suf hsuf) hDa_diff hPpre_z_le hpart2

private lemma expand_active_deriv_bd {K : Set (Mode d)} {V : Factor d}
    (hInv : Factor.Invariant K V)
    {CV CF MR MG : ℝ} (hCV1 : 1 ≤ CV) (hCF : 1 ≤ CF) (hMR : 1 ≤ MR) (hMG : 1 ≤ MG)
    (hCV : ∀ T ∈ quotientFast K V, Factor.opNorm T ≤ CV)
    (hCF_bd : ∀ i ∈ K, ∀ s : ℝ, 0 ≤ s → ‖exp (s • F i)‖ ≤ CF)
    (hMR_bd : ∀ i ∈ K, ‖R i‖ ≤ MR)
    (hMG_bd : ∀ i ∈ K, ‖G i‖ ≤ MG)
    (aw : List (ActiveDwell K)) (hv : ∀ a ∈ aw, a.Valid)
    (suf : V.Op) (hsuf : suf ∈ quotientFast K V) :
    Factor.opNorm (suf * V.induced hInv (activeDeriv_mem_transferAlgebra aw)) ≤
      CV ^ 2 * (MR * CF ^ 4 * MG) * activeTotal aw := by
  let c₁ := MR * CF ^ 4 * MG
  induction aw using List.reverseRecOn generalizing suf with
  | nil =>
    have h0 : V.induced hInv (activeDeriv_mem_transferAlgebra []) = 0 :=
      Factor.induces_unique (Factor.induces_induced hInv _) Factor.induces_zero
    rw [h0, mul_zero, Factor.opNorm_zero]; simp [activeTotal]
  | append_singleton pre a ih =>
    have hvpre : ∀ b ∈ pre, b.Valid := fun b hb => hv b (List.mem_append_left _ hb)
    have hva : a.Valid := hv a (List.mem_append_right _ (List.mem_singleton_self _))
    let Ppre_0 := V.induced hInv (activeProduct_mem_transferAlgebra pre 0)
    let Dpre := V.induced hInv (activeDeriv_mem_transferAlgebra pre)
    let Da_0 := V.induced hInv (dwellActive_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2 0)
    let Da_d := V.induced hInv (dwellDeriv_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2)
    have hDa_0_mem : Da_0 ∈ quotientFast K V := expand_active_Da0_mem hInv a
    have hind_eq := expand_active_D_append hInv pre a
    have ⟨_, hd_d, _⟩ := dwellActive_estimates hCF hMR hMG
      (hCF_bd a.1.val a.1.property) (hMR_bd a.1.val a.1.property) (hMG_bd a.1.val a.1.property)
      hva.1 hva.2.1 hva.2.2 0
    have hDa_d_le : Factor.opNorm Da_d ≤ c₁ * a.activeLen :=
      (Factor.norm_le_of_induces (Factor.induces_induced hInv _)).trans hd_d
    rw [hind_eq, mul_add, ← mul_assoc suf Da_0 Dpre]
    have hp1 : Factor.opNorm (suf * (Da_d * Ppre_0)) ≤ CV ^ 2 * c₁ * a.activeLen := by
      have hlen_nn : 0 ≤ a.activeLen := sub_nonneg.mpr hva.2.1
      calc Factor.opNorm (suf * (Da_d * Ppre_0))
          ≤ Factor.opNorm suf * (Factor.opNorm Da_d * Factor.opNorm Ppre_0) :=
            (Factor.opNorm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_left (Factor.opNorm_mul_le _ _) (Factor.opNorm_nonneg _))
        _ ≤ CV * ((c₁ * a.activeLen) * CV) :=
            mul_le_mul (hCV suf hsuf)
              (mul_le_mul hDa_d_le (expand_active_P0_bd hInv hCV pre) (Factor.opNorm_nonneg _) (by positivity))
              (mul_nonneg (Factor.opNorm_nonneg _) (Factor.opNorm_nonneg _)) (by positivity)
        _ = CV ^ 2 * c₁ * a.activeLen := by ring
    have hp2 := ih hvpre (suf * Da_0) (mul_mem_quotientFast V hsuf hDa_0_mem)
    have htot : activeTotal (pre ++ [a]) = activeTotal pre + a.activeLen := by simp [activeTotal]
    rw [htot]
    exact (Factor.opNorm_add_le _ _).trans (by linarith)

private lemma expand_active_rem_bd {K : Set (Mode d)} {V : Factor d}
    (hInv : Factor.Invariant K V)
    {CV CF MR MG : ℝ} (hCV1 : 1 ≤ CV) (hCF : 1 ≤ CF) (hMR : 1 ≤ MR) (hMG : 1 ≤ MG)
    (hCV : ∀ T ∈ quotientFast K V, Factor.opNorm T ≤ CV)
    (hCF_bd : ∀ i ∈ K, ∀ s : ℝ, 0 ≤ s → ‖exp (s • F i)‖ ≤ CF)
    (hMR_bd : ∀ i ∈ K, ‖R i‖ ≤ MR)
    (hMG_bd : ∀ i ∈ K, ‖G i‖ ≤ MG)
    (aw : List (ActiveDwell K)) (hv : ∀ a ∈ aw, a.Valid) (z : ℝ)
    (suf : V.Op) (hsuf : suf ∈ quotientFast K V) :
    let c₀ := CF * MG
    let c₁ := MR * CF ^ 4 * MG
    let c₂ := MR * CF ^ 5 * MG ^ 2
    let K₁ := CV * c₁ + c₀
    Factor.opNorm (suf * (V.induced hInv (activeProduct_mem_transferAlgebra aw z) -
      V.induced hInv (activeProduct_mem_transferAlgebra aw 0) -
      z • V.induced hInv (activeDeriv_mem_transferAlgebra aw))) ≤
      CV ^ 2 * (c₂ + c₁ * K₁) * (|z| * activeTotal aw) ^ 2 *
        Real.exp (K₁ * (|z| * activeTotal aw)) := by
  dsimp only
  let c₀ := CF * MG
  let c₁ := MR * CF ^ 4 * MG
  let c₂ := MR * CF ^ 5 * MG ^ 2
  let K₁ := CV * c₁ + c₀
  induction aw using List.reverseRecOn generalizing suf with
  | nil =>
    have h2 : V.induced hInv (activeDeriv_mem_transferAlgebra []) = 0 :=
      Factor.induces_unique (Factor.induces_induced hInv _) Factor.induces_zero
    rw [induced_activeProduct_nil_sub hInv z, h2, zero_sub]
    have hneg : -(z • (0 : V.Op)) = 0 := by
      ext v; exact neg_eq_zero.mpr (by change z • ((0 : V.Op) v) = 0; simp)
    rw [hneg, mul_zero, Factor.opNorm_zero]; simp [activeTotal]
  | append_singleton pre a ih =>
    have hvpre : ∀ b ∈ pre, b.Valid := fun b hb => hv b (List.mem_append_left _ hb)
    have hva : a.Valid := hv a (List.mem_append_right _ (List.mem_singleton_self _))
    have hDa_0_mem := expand_active_Da0_mem hInv a
    rw [expand_active_P_append hInv pre a z, expand_active_P_append hInv pre a 0,
      expand_active_D_append hInv pre a]
    have htot : activeTotal (pre ++ [a]) = activeTotal pre + a.activeLen := by simp [activeTotal]
    rw [htot]
    have ⟨_, hd_d, hd_rem⟩ := dwellActive_estimates hCF hMR hMG
      (hCF_bd a.1.val a.1.property) (hMR_bd a.1.val a.1.property) (hMG_bd a.1.val a.1.property)
      hva.1 hva.2.1 hva.2.2 z
    have hDa_rem : Factor.opNorm
        (V.induced hInv (dwellActive_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2 z) -
         V.induced hInv (dwellActive_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2 0) -
         z • V.induced hInv (dwellDeriv_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2)) ≤
        c₂ * (|z| * a.activeLen) ^ 2 * Real.exp (c₀ * (|z| * a.activeLen)) := by
      have h := Factor.norm_le_of_induces (Factor.induces_sub
        (Factor.induces_sub
          (Factor.induces_induced hInv (dwellActive_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2 z))
          (Factor.induces_induced hInv (dwellActive_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2 0)))
        (Factor.induces_smul z
          (Factor.induces_induced hInv (dwellDeriv_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2))))
      refine h.trans ?_
      change ‖dwellActive a.1.val a.2.1.val a.2.2.1 a.2.2.2 z -
        dwellActive a.1.val a.2.1.val a.2.2.1 a.2.2.2 0 -
        z • dwellDeriv a.1.val a.2.1.val a.2.2.1 a.2.2.2‖ ≤ _
      rw [dwellActive_zero]
      exact hd_rem.trans_eq (by dsimp only [c₀, c₂, ActiveDwell.activeLen]; simp only [mul_assoc])
    have hDa_d : Factor.opNorm
        (V.induced hInv (dwellDeriv_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2)) ≤
        c₁ * a.activeLen :=
      (Factor.norm_le_of_induces (Factor.induces_induced hInv _)).trans hd_d
    have htel_pre := expand_active_tel hInv hCV1 hCF hMR hMG hCV hCF_bd hMR_bd hMG_bd
      pre hvpre z 1 (one_mem_quotientFast V)
    rw [one_mul] at htel_pre
    have hdiff_pre : Factor.opNorm
        (V.induced hInv (activeProduct_mem_transferAlgebra pre z) -
         V.induced hInv (activeProduct_mem_transferAlgebra pre 0)) ≤
        CV * K₁ * (|z| * activeTotal pre) * Real.exp (K₁ * (|z| * activeTotal pre)) := by
      have hS_nn : 0 ≤ |z| * activeTotal pre := mul_nonneg (abs_nonneg z) (activeTotal_nonneg hvpre)
      exact htel_pre.trans (by
        calc CV * (Real.exp (K₁ * (|z| * activeTotal pre)) - 1)
            ≤ CV * (K₁ * (|z| * activeTotal pre) * Real.exp (K₁ * (|z| * activeTotal pre))) := by
              gcongr; exact exp_sub_one_le_mul_exp (by positivity)
          _ = _ := by ring)
    have hPpre_z_le : Factor.opNorm (V.induced hInv (activeProduct_mem_transferAlgebra pre z)) ≤
        CV * Real.exp (K₁ * (|z| * activeTotal pre)) := by
      have h := abstract_tri Factor.opNorm_add_le _ _ htel_pre (expand_active_P0_bd hInv hCV pre)
      linarith
    have hpart3 := ih hvpre
      (suf * V.induced hInv (dwellActive_mem_transferAlgebra a.1.property a.2.1.val a.2.2.1 a.2.2.2 0))
      (mul_mem_quotientFast V hsuf hDa_0_mem)
    exact abstract_rem_step (· • ·) Factor.opNorm_add_le Factor.opNorm_mul_le Factor.opNorm_smul
      Factor.opNorm_nonneg
      (fun c X Y => by ext v; exact smul_add c (X v) (Y v))
      (fun c X Y => by ext v; exact smul_sub c (X v) (Y v))
      (fun c X Y => by ext v; exact X.map_smul c (Y v))
      (fun _ _ _ => by ext v; rfl)
      suf _ _ _ _ _ _ rfl (by linarith) (by positivity) (by positivity) (by positivity)
      (sub_nonneg.mpr hva.2.1) (activeTotal_nonneg hvpre)
      (hCV suf hsuf) hDa_rem hDa_d hdiff_pre hPpre_z_le hpart3

/-- Exact norm bound via right-splitting (unperturbed prefix on left, single active dwell in middle,
perturbed suffix on right). -/
lemma lemma_expand_active_clean {K : Set (Mode d)} (hM : Model K) {V : Factor d}
    (hInv : Factor.Invariant K V) (hB : Bounded (quotientFast K V)) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ (aw : List (ActiveDwell K)), (∀ a ∈ aw, a.Valid) → ∀ z : ℝ,
      let S := activeTotal aw
      let t := |z| * S
      let Pz := V.induced hInv (activeProduct_mem_transferAlgebra aw z)
      let P0 := V.induced hInv (activeProduct_mem_transferAlgebra aw 0)
      let D0 := V.induced hInv (activeDeriv_mem_transferAlgebra aw)
      ‖Pz‖ ≤ K₀ * Real.exp (K₀ * t) ∧
      ‖D0‖ ≤ K₀ ^ 2 * S ∧
      ‖Pz - P0‖ ≤ K₀ ^ 2 * t * Real.exp (K₀ * t) ∧
      ‖Pz - P0 - z • D0‖ ≤ K₀ ^ 3 * t ^ 2 * Real.exp (K₀ * t) := by
  obtain ⟨CV0, hCV0⟩ := hB
  let CV := max CV0 1
  have hCV1 : 1 ≤ CV := le_max_right _ _
  have hCV : ∀ T ∈ quotientFast K V, Factor.opNorm T ≤ CV := fun T hT => (hCV0 T hT).trans (le_max_left _ _)
  obtain ⟨CF, MR, MG, hCF, hMR, hMG, hCF_bd, hMR_bd, hMG_bd⟩ := uniform_fast_constants hM
  let c₀ := CF * MG
  let c₁ := MR * CF ^ 4 * MG
  let c₂ := MR * CF ^ 5 * MG ^ 2
  let K₁ := CV * c₁ + c₀
  let K₀ := max (max CV (CV ^ 2 * c₁)) (max K₁ (CV ^ 2 * (c₂ + c₁ * K₁)))
  have hK₀_1 : 1 ≤ K₀ := hCV1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCV_le : CV ≤ K₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hK₁_le : K₁ ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hK2 : CV ^ 2 * c₁ ≤ K₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hK3 : CV ^ 2 * (c₂ + c₁ * K₁) ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K₀, hK₀_1, fun aw hv z => ?_⟩
  have ht_nn : 0 ≤ |z| * activeTotal aw := mul_nonneg (abs_nonneg z) (activeTotal_nonneg hv)
  have h1 := expand_active_tel hInv hCV1 hCF hMR hMG hCV hCF_bd hMR_bd hMG_bd
    aw hv z 1 (one_mem_quotientFast V)
  rw [one_mul] at h1
  have h2 := expand_active_deriv_bd hInv hCV1 hCF hMR hMG hCV hCF_bd hMR_bd hMG_bd
    aw hv 1 (one_mem_quotientFast V)
  rw [one_mul] at h2
  have h3 := expand_active_rem_bd hInv hCV1 hCF hMR hMG hCV hCF_bd hMR_bd hMG_bd
    aw hv z 1 (one_mem_quotientFast V)
  rw [one_mul] at h3
  have hP0_le := expand_active_P0_bd hInv hCV aw
  have hE_le : Real.exp (K₁ * (|z| * activeTotal aw)) ≤ Real.exp (K₀ * (|z| * activeTotal aw)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  change Factor.opNorm _ ≤ _ ∧ Factor.opNorm _ ≤ _ ∧ Factor.opNorm _ ≤ _ ∧ Factor.opNorm _ ≤ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htri := Factor.opNorm_add_le
      (V.induced hInv (activeProduct_mem_transferAlgebra aw z) -
        V.induced hInv (activeProduct_mem_transferAlgebra aw 0))
      (V.induced hInv (activeProduct_mem_transferAlgebra aw 0))
    rw [sub_add_cancel] at htri
    calc _ ≤ CV * Real.exp (K₁ * (|z| * activeTotal aw)) := by linarith
      _ ≤ K₀ * Real.exp (K₀ * (|z| * activeTotal aw)) := by gcongr
  · calc _ ≤ CV ^ 2 * c₁ * activeTotal aw := h2
      _ ≤ K₀ * activeTotal aw := mul_le_mul_of_nonneg_right hK2 (activeTotal_nonneg hv)
      _ ≤ K₀ ^ 2 * activeTotal aw :=
          mul_le_mul_of_nonneg_right (by nlinarith [hK₀_1]) (activeTotal_nonneg hv)
  · calc _ ≤ CV * (Real.exp (K₁ * (|z| * activeTotal aw)) - 1) := h1
      _ ≤ CV * (K₁ * (|z| * activeTotal aw) * Real.exp (K₁ * (|z| * activeTotal aw))) := by
          gcongr; exact exp_sub_one_le_mul_exp (by positivity)
      _ = (CV * K₁) * (|z| * activeTotal aw) * Real.exp (K₁ * (|z| * activeTotal aw)) := by ring
      _ ≤ (K₀ * K₀) * (|z| * activeTotal aw) * Real.exp (K₀ * (|z| * activeTotal aw)) := by gcongr
      _ = K₀ ^ 2 * (|z| * activeTotal aw) * Real.exp (K₀ * (|z| * activeTotal aw)) := by ring
  · calc _ ≤ CV ^ 2 * (c₂ + c₁ * K₁) * (|z| * activeTotal aw) ^ 2 *
            Real.exp (K₁ * (|z| * activeTotal aw)) := h3
      _ ≤ K₀ * (|z| * activeTotal aw) ^ 2 * Real.exp (K₀ * (|z| * activeTotal aw)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right hK3 (sq_nonneg _))
            hE_le (Real.exp_pos _).le (by positivity)
      _ ≤ K₀ ^ 3 * (|z| * activeTotal aw) ^ 2 * Real.exp (K₀ * (|z| * activeTotal aw)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (by
                have hsq : K₀ ≤ K₀ ^ 2 := by nlinarith [hK₀_1]
                nlinarith [hK₀_1, hsq])
              (sq_nonneg _))
            (Real.exp_pos _).le

/-- Lemma 4.4 specialized to full completed words `w : Word K`. -/
lemma lemma_expand_word {K : Set (Mode d)} (hM : Model K) {V : Factor d}
    (hInv : Factor.Invariant K V) (hB : Bounded (quotientFast K V)) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ (w : Word K) (ε : ℝ),
      let S := duration w
      let t := |ε| * S
      let Yε := V.induced hInv (Yword_mem_transferAlgebra w ε)
      let U0 := V.induced hInv (Yword_mem_transferAlgebra w 0)
      let W0 := V.induced hInv (variation_mem_transferAlgebra w)
      ‖Yε‖ ≤ K₀ * Real.exp (K₀ * t) ∧
      ‖W0‖ ≤ K₀ ^ 2 * S ∧
      ‖Yε - U0‖ ≤ K₀ ^ 2 * t * Real.exp (K₀ * t) ∧
      ‖Yε - U0 - ε • W0‖ ≤ K₀ ^ 3 * t ^ 2 * Real.exp (K₀ * t) := by
  obtain ⟨K₀, hK₀, hbd⟩ := lemma_expand_active_clean hM hInv hB
  refine ⟨K₀, hK₀, fun w ε => ?_⟩
  have hv : ∀ a ∈ wordToActive w, a.Valid := fun a ha => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨le_rfl, b.2.property.le, le_rfl⟩
  have h := hbd (wordToActive w) hv ε
  have hind_congr : ∀ {X Y : Mat d} {hX : X ∈ transferAlgebra K} {hY : Y ∈ transferAlgebra K},
      X = Y → V.induced hInv hX = V.induced hInv hY := fun h => by subst h; rfl
  have h1 := hind_congr (hX := activeProduct_mem_transferAlgebra (wordToActive w) ε)
    (hY := Yword_mem_transferAlgebra w ε) (activeProduct_wordToActive w ε)
  have h2 := hind_congr (hX := activeProduct_mem_transferAlgebra (wordToActive w) 0)
    (hY := Yword_mem_transferAlgebra w 0) (activeProduct_wordToActive w 0)
  have h3 := hind_congr (hX := activeDeriv_mem_transferAlgebra (wordToActive w))
    (hY := variation_mem_transferAlgebra w) (activeDeriv_wordToActive w)
  simpa only [activeTotal_wordToActive, h1, h2, h3] using h

/-! ### Immediate consequences: `slowMax K ≤ contactRate K V < ⊤` -/

lemma slowMax_le_contactRate (V : Factor d) : slowMax K ≤ contactRate K V := by
  refine le_iInf fun b => le_iInf fun hb => hb.1

lemma contactRate_lt_top {K : Set (Mode d)} (hM : Model K) {V : Factor d}
    (hInv : Factor.Invariant K V) (hB : Bounded (quotientFast K V)) :
    contactRate K V < ⊤ := by
  let _ := Factor.factorNormedSpace V
  let _ : NormedRing V.Op := ContinuousLinearMap.toNormedRing
  let _ : NormedSpace ℝ V.Op := ContinuousLinearMap.toNormedSpace
  have h0_vec : ‖(0 : V.Space)‖ = 0 :=
    @norm_zero V.Space (Submodule.Quotient.normedAddCommGroup V.lower).toSeminormedAddCommGroup.toSeminormedAddGroup
  have hnorm_smul_op : ∀ (c : ℝ) (T : V.Op), ‖c • T‖ = |c| * ‖T‖ := fun c T => by
    rw [norm_smul, Real.norm_eq_abs]
  have hnorm_smul_vec : ∀ (c : ℝ) (x : V.Space), ‖c • x‖ = |c| * ‖x‖ := fun c x => by
    have hsm : ∀ (a : ℝ) (y : V.Space), ‖a • y‖ ≤ |a| * ‖y‖ :=
      fun a y => (Factor.factorNormedSpace V).norm_smul_le a y
    by_cases hc : c = 0
    · simp [hc, h0_vec]
    · apply le_antisymm (hsm c x)
      have h := hsm c⁻¹ (c • x)
      rw [inv_smul_smul₀ hc, abs_inv] at h
      have hp : 0 < |c| := abs_pos.mpr hc
      have hm := mul_le_mul_of_nonneg_left h hp.le
      rwa [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at hm
  -- Construct the supremum norm N x = sSup {‖T x‖ | T ∈ quotientFast K V}
  obtain ⟨CV0, hCV0⟩ := hB
  let CV := max CV0 1
  have hCV1 : 1 ≤ CV := le_max_right _ _
  let valSet : V.Space → Set ℝ := fun x => (fun T : V.Op => ‖T x‖) '' quotientFast K V
  have hval_ne : ∀ x, (valSet x).Nonempty := fun x => ⟨‖x‖, 1, one_mem_quotientFast V, by simp⟩
  have hval_bdd : ∀ x, BddAbove (valSet x) := fun x =>
    ⟨CV * ‖x‖, by
      rintro _ ⟨T, hT, rfl⟩
      exact (Factor.factor_le_opNorm T x).trans
        (mul_le_mul_of_nonneg_right ((hCV0 T hT).trans (le_max_left _ _)) (norm_nonneg x))⟩
  let N : V.Space → ℝ := fun x => sSup (valSet x)
  have hN_ge : ∀ x, ‖x‖ ≤ N x := fun x =>
    le_csSup (hval_bdd x) ⟨1, one_mem_quotientFast V, by simp⟩
  have hN_le : ∀ x, N x ≤ CV * ‖x‖ := fun x =>
    csSup_le (hval_ne x) (by
      rintro _ ⟨T, hT, rfl⟩
      exact (Factor.factor_le_opNorm T x).trans
        (mul_le_mul_of_nonneg_right ((hCV0 T hT).trans (le_max_left _ _)) (norm_nonneg x)))
  have hN : IsNormOn V N := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply le_antisymm
      · have := hN_le 0; rwa [h0_vec, mul_zero] at this
      · have := hN_ge 0; rwa [h0_vec] at this
    · intro x hx
      exact lt_of_lt_of_le (norm_pos_iff.mpr hx) (hN_ge x)
    · intro x y
      refine csSup_le (hval_ne (x + y)) ?_
      rintro _ ⟨T, hT, rfl⟩
      calc ‖T (x + y)‖ = ‖T x + T y‖ := by rw [map_add]
        _ ≤ ‖T x‖ + ‖T y‖ := norm_add_le _ _
        _ ≤ N x + N y := add_le_add
            (le_csSup (hval_bdd x) ⟨T, hT, rfl⟩)
            (le_csSup (hval_bdd y) ⟨T, hT, rfl⟩)
    · intro c x
      by_cases hc : c = 0
      · simp only [hc, zero_smul, abs_zero, zero_mul]
        apply le_antisymm
        · have := hN_le 0; rwa [h0_vec, mul_zero] at this
        · have := hN_ge 0; rwa [h0_vec] at this
      · apply le_antisymm
        · refine csSup_le (hval_ne (c • x)) ?_
          rintro _ ⟨T, hT, rfl⟩
          dsimp
          rw [map_smul, hnorm_smul_vec]
          exact mul_le_mul_of_nonneg_left (le_csSup (hval_bdd x) ⟨T, hT, rfl⟩) (abs_nonneg c)
        · have hpos : 0 < |c| := abs_pos.mpr hc
          rw [← le_div_iff₀' hpos]
          refine csSup_le (hval_ne x) ?_
          rintro _ ⟨T, hT, rfl⟩
          rw [le_div_iff₀' hpos]
          have hmem : ‖T (c • x)‖ ∈ valSet (c • x) := ⟨T, hT, rfl⟩
          have := le_csSup (hval_bdd (c • x)) hmem
          rwa [map_smul, hnorm_smul_vec] at this
  -- 1. Nonexpansion of U i s on N
  have hU_ne : ∀ i ∈ K, ∀ s : ℝ, 0 ≤ s → ∃ T : V.Op, V.Induces (U i s) T ∧ ∀ x, N (T x) ≤ N x := by
    intro i hi s hs
    refine ⟨V.induced hInv (U_mem_transferAlgebra hi s), Factor.induces_induced hInv _, fun x => ?_⟩
    refine csSup_le (hval_ne _) ?_
    rintro _ ⟨S, hS, rfl⟩
    exact le_csSup (hval_bdd x) ⟨S * V.induced hInv (U_mem_transferAlgebra hi s),
      mul_mem_quotientFast V hS (U_induced_mem_quotientFast hInv hi hs), rfl⟩
  -- 2. Bound `L i t` and `driftPairs` directly with a finite `b`!
  obtain ⟨a, _, _, ha_eq, _, _, _⟩ := slowMax_eq_coe_and_attained hM
  obtain ⟨K₀, hK₀, hexp_bd⟩ := lemma_expand_word hM hInv ⟨CV0, hCV0⟩
  obtain ⟨_, MR, _, _, hMR, _, _, hMR_bd, _⟩ := uniform_fast_constants hM
  obtain ⟨B_M, hBM1, hBM⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ i ∈ K, ‖J i‖ ≤ B ∧ ‖q i‖ ≤ B ∧ ‖M i‖ ≤ B := by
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
    refine ⟨1 + ∑ ℓ : Fin (d + 1), Bℓ ℓ, by linarith [Finset.sum_nonneg (s := Finset.univ) fun ℓ _ => hBℓ ℓ],
      fun i hi => ?_⟩
    have hle := Finset.single_le_sum (fun ℓ _ => hBℓ ℓ) (Finset.mem_univ i.1)
    have ⟨h1, h2, h3⟩ := hBℓ_bd i.1 i ⟨hi, rfl⟩
    exact ⟨by change ‖JF i.1 i‖ ≤ _; linarith,
           by change ‖qF i.1 i‖ ≤ _; linarith,
           by change ‖MF i.1 i‖ ≤ _; linarith⟩
  let b : ℝ := max a (max (CV * MR * B_M ^ 3 + B_M) (CV * K₀ ^ 2))
  have hb_adm : Admissible K V b := by
    refine ⟨by rw [ha_eq]; exact EReal.coe_le_coe_iff.mpr (le_max_left _ _), N, hN, hU_ne, ?_, ?_⟩
    · intro i hi t ht
      refine ⟨V.induced hInv (L_mem_transferAlgebra hM hi ht), Factor.induces_induced hInv _, fun x => ?_⟩
      have ⟨hJi, hqi, hMi⟩ := hBM i hi
      have hdiff : ‖L i t - L i 0‖ ≤ MR * B_M ^ 3 * t * Real.exp (B_M * t) := by
        have _ : NeZero (ell i) := ⟨by have := (hM.2.2.2 i hi).1; omega⟩
        have heq : L i t - L i 0 = R i * (J i * (exp (t • M i) - 1) * q i) := by
          simp only [L, zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Matrix.mul_assoc,
            ← Matrix.mul_sub]
          congr 2
          rw [Matrix.sub_mul, Matrix.one_mul]
        have hexp : ‖exp (t • M i) - 1‖ ≤ B_M * t * Real.exp (B_M * t) := by
          have h := norm_exp_add_sub_le_of_exp_bound (A := (0 : Mat (ell i))) (B := M i) (C := 1)
            zero_le_one (fun s _ => by simp) ht
          simp only [zero_add, smul_zero, NormedSpace.exp_zero, one_pow, one_mul] at h
          exact h.trans (by gcongr)
        rw [heq]
        calc ‖R i * (J i * (exp (t • M i) - 1) * q i)‖
            ≤ ‖R i‖ * (‖J i‖ * ‖exp (t • M i) - 1‖ * ‖q i‖) :=
              (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
                ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
                  (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _))
          _ ≤ MR * (B_M * (B_M * t * Real.exp (B_M * t)) * B_M) := by gcongr; exact hMR_bd i hi
          _ = MR * B_M ^ 3 * t * Real.exp (B_M * t) := by ring
      have hL0_le : N (V.induced hInv (L_mem_transferAlgebra hM hi le_rfl) x) ≤ N x := by
        refine csSup_le (hval_ne _) ?_
        rintro _ ⟨S, hS, rfl⟩
        exact le_csSup (hval_bdd x) ⟨S * V.induced hInv (L_mem_transferAlgebra hM hi le_rfl),
          mul_mem_quotientFast V hS (L0_induced_mem_quotientFast hM hInv hi), rfl⟩
      have hsub_le : N ((V.induced hInv (L_mem_transferAlgebra hM hi ht) -
          V.induced hInv (L_mem_transferAlgebra hM hi le_rfl)) x) ≤
          CV * MR * B_M ^ 3 * t * Real.exp (B_M * t) * N x := by
        calc _ ≤ CV * ‖(V.induced hInv (L_mem_transferAlgebra hM hi ht) -
                V.induced hInv (L_mem_transferAlgebra hM hi le_rfl)) x‖ := hN_le _
          _ ≤ CV * (‖V.induced hInv (L_mem_transferAlgebra hM hi ht) -
                V.induced hInv (L_mem_transferAlgebra hM hi le_rfl)‖ * ‖x‖) := by
              gcongr; exact Factor.factor_le_opNorm _ x
          _ ≤ CV * (MR * B_M ^ 3 * t * Real.exp (B_M * t) * N x) := by
              gcongr
              · exact (Factor.norm_le_of_induces (Factor.induces_sub
                  (Factor.induces_induced hInv _) (Factor.induces_induced hInv _))).trans hdiff
              · exact hN_ge x
          _ = _ := by ring
      have htri : N (V.induced hInv (L_mem_transferAlgebra hM hi ht) x) ≤
          N ((V.induced hInv (L_mem_transferAlgebra hM hi ht) -
            V.induced hInv (L_mem_transferAlgebra hM hi le_rfl)) x) +
          N (V.induced hInv (L_mem_transferAlgebra hM hi le_rfl) x) := by
        have := hN.2.2.1
          ((V.induced hInv (L_mem_transferAlgebra hM hi ht) -
            V.induced hInv (L_mem_transferAlgebra hM hi le_rfl)) x)
          (V.induced hInv (L_mem_transferAlgebra hM hi le_rfl) x)
        simpa [sub_add_cancel] using this
      have hb_ge : CV * MR * B_M ^ 3 + B_M ≤ b := (le_max_left _ _).trans (le_max_right _ _)
      have hme := mul_exp_le_exp_add_sub_one
        (a := CV * MR * B_M ^ 3 * t) (b := B_M * t) (by positivity) (by positivity)
      calc N (V.induced hInv (L_mem_transferAlgebra hM hi ht) x)
          ≤ (1 + CV * MR * B_M ^ 3 * t * Real.exp (B_M * t)) * N x := by linarith
        _ ≤ Real.exp ((CV * MR * B_M ^ 3 + B_M) * t) * N x := by
            have hNnn : 0 ≤ N x := (norm_nonneg x).trans (hN_ge x)
            have : CV * MR * B_M ^ 3 * t * Real.exp (B_M * t) ≤
                Real.exp ((CV * MR * B_M ^ 3 + B_M) * t) - 1 := by
              rw [add_mul]; exact hme
            nlinarith
        _ ≤ Real.exp (b * t) * N x := by
            have hNnn : 0 ≤ N x := (norm_nonneg x).trans (hN_ge x)
            gcongr
    · rintro ⟨Uop, Dop⟩ ⟨w, u, v, huv, hdur, hlim⟩ x p hx hp _
      have hD_norm : ‖Dop‖ ≤ K₀ ^ 2 := by
        have hlim_v : Tendsto (fun n => (duration (w n))⁻¹ • v n) atTop (𝓝 Dop) :=
          (continuous_snd.tendsto (Uop, Dop)).comp hlim
        refine le_of_tendsto ((Factor.factor_norm_continuous V).tendsto Dop |>.comp hlim_v)
          (Eventually.of_forall fun n => ?_)
        dsimp
        have ⟨hpos, _, hv_ind⟩ := huv n
        rw [hnorm_smul_op, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
        have hvn : ‖v n‖ ≤ K₀ ^ 2 * duration (w n) := by
          have heq := Factor.induces_unique hv_ind (Factor.induces_induced hInv (variation_mem_transferAlgebra (w n)))
          rw [heq]; exact (hexp_bd (w n) 0).2.1
        calc (duration (w n))⁻¹ * ‖v n‖
            ≤ (duration (w n))⁻¹ * (K₀ ^ 2 * duration (w n)) := by gcongr
          _ = K₀ ^ 2 := by field_simp [hpos.ne']
      calc p (Dop x) ≤ |p (Dop x)| := le_abs_self _
        _ ≤ N (Dop x) := unitDual_le hN hp (Dop x)
        _ ≤ CV * ‖Dop x‖ := hN_le _
        _ ≤ CV * (‖Dop‖ * ‖x‖) := by gcongr; exact Factor.factor_le_opNorm Dop x
        _ ≤ CV * (K₀ ^ 2 * N x) := by gcongr; exact hN_ge x
        _ = CV * K₀ ^ 2 := by rw [hx, mul_one]
        _ ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  calc contactRate K V ≤ (b : EReal) := iInf_le_of_le b (iInf_le_of_le hb_adm le_rfl)
    _ < ⊤ := EReal.coe_lt_top b

end ImpulsiveProof

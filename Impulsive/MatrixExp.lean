module
public import Impulsive.Rates
public import DAE.Exponential
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Matrix exponentials, Duhamel formulas, and spectral-abscissa bounds

Provides general differentiation and Duhamel identities for matrix exponentials under
`Matrix.Norms.L2Operator`, a Gronwall perturbation estimate, eigenvalue-to-radius lower bounds,
single-matrix Hurwitz/spectral-abscissa exponential decay, and uniform compactness-based
(`T`-step) exponential bounds for continuous families and small perturbations.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace MeasureTheory intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace ImpulsiveProof

/-! ### Exponential algebra and derivatives -/

lemma mat_exp_add_smul {n : ℕ} (A : Mat n) (s t : ℝ) :
    exp ((s + t) • A) = exp (s • A) * exp (t • A) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat n)
  rw [add_smul, exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)]

lemma mat_exp_neg_mul {n : ℕ} (A : Mat n) (s : ℝ) :
    exp ((-s) • A) * exp (s • A) = 1 := by
  rw [← mat_exp_add_smul]; simp

lemma mat_exp_mul_neg {n : ℕ} (A : Mat n) (s : ℝ) :
    exp (s • A) * exp ((-s) • A) = 1 := by
  rw [← mat_exp_add_smul]; simp

lemma mat_exp_nat_mul {n : ℕ} (A : Mat n) (k : ℕ) (s : ℝ) :
    exp (((k : ℝ) * s) • A) = (exp (s • A)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, mat_exp_add_smul, ih, pow_succ]

lemma mat_exp_zero {n : ℕ} (A : Mat n) : exp ((0 : ℝ) • A) = 1 := by simp

lemma continuous_mat_exp_smul {n : ℕ} (A : Mat n) : Continuous (fun t : ℝ => exp (t • A)) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat n)
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

lemma hasDerivAt_exp_smul_left {n : ℕ} [NeZero n] (A : Mat n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • A)) (A * exp (t • A)) t := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat n)
  have h0 : HasDerivAt (fun h : ℝ => exp (h • A)) A 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_smul, exp_zero, zero_add]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hδ : 0 < min (1 : ℝ) (c / (‖A‖ ^ 2 * Real.exp ‖A‖ + 1)) := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have h1 : |h| ≤ 1 := (hh.trans_le (min_le_left _ _)).le
    have h2 : |h| < c / (‖A‖ ^ 2 * Real.exp ‖A‖ + 1) := hh.trans_le (min_le_right _ _)
    have hrem : ‖exp (h • A) - (1 + h • A)‖ ≤ (‖A‖ ^ 2 * Real.exp ‖A‖) * |h| ^ 2 := by
      refine (SwitchedDAE.norm_exp_sub_linear (h • A)).trans ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      have hle : |h| * ‖A‖ ≤ ‖A‖ := mul_le_of_le_one_left (norm_nonneg A) h1
      calc |h| ^ 2 * ‖A‖ ^ 2 * Real.exp (|h| * ‖A‖)
          ≤ |h| ^ 2 * ‖A‖ ^ 2 * Real.exp ‖A‖ := by gcongr
        _ = (‖A‖ ^ 2 * Real.exp ‖A‖) * |h| ^ 2 := by ring
    have hsub : exp (h • A) - 1 - h • A = exp (h • A) - (1 + h • A) := by abel
    rw [hsub]
    calc ‖exp (h • A) - (1 + h • A)‖
        ≤ (‖A‖ ^ 2 * Real.exp ‖A‖) * |h| ^ 2 := hrem
      _ ≤ ((‖A‖ ^ 2 * Real.exp ‖A‖ + 1) * |h|) * |h| := by
          have : 0 ≤ |h| ^ 2 := sq_nonneg |h|
          nlinarith
      _ ≤ c * |h| := by
          have hm := mul_lt_mul_of_pos_left h2 (by positivity : 0 < ‖A‖ ^ 2 * Real.exp ‖A‖ + 1)
          rw [mul_div_cancel₀ _ (by positivity)] at hm
          exact mul_le_mul_of_nonneg_right hm.le (abs_nonneg h)
      _ = c * ‖h‖ := by rw [Real.norm_eq_abs]
  have hcomp : HasDerivAt (fun s : ℝ => exp ((s - t) • A) * exp (t • A)) (A * exp (t • A)) t := by
    have hsub : HasDerivAt (fun s : ℝ => exp ((s - t) • A)) A t := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have h0' := hasDerivAt_iff_isLittleO_nhds_zero.mp h0
      refine h0'.congr' (Eventually.of_forall fun h => ?_) (Eventually.of_forall fun _ => rfl)
      simp
    exact hsub.mul_const (exp (t • A))
  exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => by
    change exp (s • A) = exp ((s - t) • A) * exp (t • A)
    rw [← mat_exp_add_smul, sub_add_cancel])

lemma hasDerivAt_exp_smul_right {n : ℕ} [NeZero n] (A : Mat n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • A)) (exp (t • A) * A) t := by
  have h := hasDerivAt_exp_smul_left A t
  have hcomm : A * exp (t • A) = exp (t • A) * A := by
    let := NormedAlgebra.restrictScalars ℚ ℝ (Mat n)
    have hc : Commute A (t • A) := (Commute.refl A).smul_right t
    exact hc.exp_right.eq
  rwa [hcomm] at h

/-! ### Duhamel formulas and Gronwall perturbation estimates -/

lemma duhamel_left {n : ℕ} [NeZero n] (A B : Mat n) (t : ℝ) :
    exp (t • (A + B)) - exp (t • A) =
      ∫ u in (0 : ℝ)..t, exp ((t - u) • A) * B * exp (u • (A + B)) := by
  let g : ℝ → Mat n := fun u => exp ((t - u) • A) * exp (u • (A + B))
  let g' : ℝ → Mat n := fun u => exp ((t - u) • A) * B * exp (u • (A + B))
  have hg : ∀ u ∈ Set.uIcc (0 : ℝ) t, HasDerivAt g (g' u) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ => exp ((t - s) • A)) (-(exp ((t - u) • A) * A)) u := by
      have hf : HasDerivAt (fun s : ℝ => t - s) (-1) u := (hasDerivAt_id u).const_sub t
      have hh := (hasDerivAt_exp_smul_right A (t - u)).scomp u hf
      have heq : -(exp ((t - u) • A) * A) = (-1 : ℝ) • (exp ((t - u) • A) * A) := by
        rw [neg_one_smul]
      rw [heq]
      exact hh
    have h2 : HasDerivAt (fun s : ℝ => exp (s • (A + B))) ((A + B) * exp (u • (A + B))) u :=
      hasDerivAt_exp_smul_left (A + B) u
    have hmul := h1.mul h2
    have heq : -(exp ((t - u) • A) * A) * exp (u • (A + B)) +
        exp ((t - u) • A) * ((A + B) * exp (u • (A + B))) = g' u := by
      simp only [g', mul_add, add_mul, neg_mul, mul_assoc]
      abel
    rwa [heq] at hmul
  have hint : IntervalIntegrable g' volume (0 : ℝ) t := by
    refine Continuous.intervalIntegrable ?_ 0 t
    exact (((continuous_mat_exp_smul A).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (continuous_mat_exp_smul (A + B))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg hint
  calc exp (t • (A + B)) - exp (t • A)
      = g t - g 0 := by simp [g]
    _ = ∫ u in (0 : ℝ)..t, g' u := hftc.symm

lemma duhamel_right {n : ℕ} [NeZero n] (A B : Mat n) (t : ℝ) :
    exp (t • (A + B)) - exp (t • A) =
      ∫ u in (0 : ℝ)..t, exp ((t - u) • (A + B)) * B * exp (u • A) := by
  have h := duhamel_left (A + B) (-B) t
  have heq : A + B + -B = A := by abel
  rw [heq] at h
  calc exp (t • (A + B)) - exp (t • A)
      = -(exp (t • A) - exp (t • (A + B))) := by abel
    _ = -(∫ u in (0 : ℝ)..t, exp ((t - u) • (A + B)) * (-B) * exp (u • A)) := by rw [h]
    _ = ∫ u in (0 : ℝ)..t, -(exp ((t - u) • (A + B)) * (-B) * exp (u • A)) :=
        (intervalIntegral.integral_neg).symm
    _ = ∫ u in (0 : ℝ)..t, exp ((t - u) • (A + B)) * B * exp (u • A) := by
        simp [mul_neg, neg_mul]

/-- Integral Gronwall inequality via `norm_le_gronwallBound_of_norm_deriv_right_le`. -/
lemma continuous_gronwall {f : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ f t)
    (_hc : 0 ≤ c) (hd : 0 ≤ d)
    (hbound : ∀ t ∈ Set.Icc a b, f t ≤ c + d * ∫ u in a..t, f u) :
    ∀ t ∈ Set.Icc a b, f t ≤ c * Real.exp (d * (t - a)) := by
  let F : ℝ → ℝ := fun t => ∫ u in a..t, f u
  have hF_deriv : ∀ t ∈ Set.Ico a b, HasDerivWithinAt F (f t) (Set.Ici t) t := by
    intro t ht
    rw [hasDerivWithinAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hcont : ContinuousWithinAt f (Set.Ici t) t :=
      (hf.continuousWithinAt ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) fun _ hx => ⟨ht.1.trans hx.1, hx.2⟩)
    obtain ⟨δ, hδ, hδ_bd⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
    filter_upwards [Ico_mem_nhdsGE (show t < min b (t + δ) by exact lt_min ht.2 (by linarith))] with s hs
    have hts : t ≤ s := hs.1
    have hsb : s ≤ b := (hs.2.trans_le (min_le_left _ _)).le
    have hsd : s - t < δ := by linarith [hs.2.trans_le (min_le_right _ _)]
    have hsplit : F s - F t = ∫ u in t..s, f u :=
      intervalIntegral.integral_interval_sub_left
        ((hf.mono (Set.Icc_subset_Icc le_rfl hsb)).intervalIntegrable_of_Icc (ht.1.trans hts))
        ((hf.mono (Set.Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1)
    have hconst : (s - t) • f t = ∫ _ in t..s, f t := by simp
    have hsub_eq : F s - F t - (s - t) • f t = ∫ u in t..s, (f u - f t) := by
      rw [hsplit, hconst,
        intervalIntegral.integral_sub
          ((hf.mono (Set.Icc_subset_Icc ht.1 hsb)).intervalIntegrable_of_Icc hts)
          intervalIntegrable_const]
    rw [hsub_eq]
    have hbd := (intervalIntegral.norm_integral_le_integral_norm hts).trans
      (intervalIntegral.integral_mono_on hts
        (((hf.mono (Set.Icc_subset_Icc ht.1 hsb)).sub continuousOn_const).norm.intervalIntegrable_of_Icc hts)
        (intervalIntegrable_const (μ := volume)) fun u hu =>
          (hδ_bd hu.1 (by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
            linarith [hu.2])).le)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
    simpa [Real.norm_of_nonneg (sub_nonneg.mpr hts), mul_comm] using hbd
  have hF_cont : ContinuousOn F (Set.Icc a b) := by
    have hint : IntegrableOn f (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab]; exact hf.integrableOn_Icc
    exact (intervalIntegral.continuousOn_primitive_interval hint).mono (by rw [Set.uIcc_of_le hab])
  have hF_nn : ∀ t ∈ Set.Icc a b, 0 ≤ F t := fun t ht =>
    intervalIntegral.integral_nonneg ht.1 (fun u hu => hnn u ⟨hu.1, hu.2.trans ht.2⟩)
  have hgron : ∀ t ∈ Set.Icc a b, ‖F t‖ ≤ gronwallBound 0 d c (t - a) :=
    norm_le_gronwallBound_of_norm_deriv_right_le hF_cont hF_deriv
      (by simp [F])
      (fun t ht => by
        rw [Real.norm_of_nonneg (hnn t ⟨ht.1, ht.2.le⟩),
            Real.norm_of_nonneg (hF_nn t ⟨ht.1, ht.2.le⟩)]
        linarith [hbound t ⟨ht.1, ht.2.le⟩])
  intro t ht
  have hFt := hgron t ht
  rw [Real.norm_of_nonneg (hF_nn t ht)] at hFt
  rcases eq_or_lt_of_le hd with rfl | hdpos
  · simpa using hbound t ht
  · have hgb : gronwallBound 0 d c (t - a) = c / d * (Real.exp (d * (t - a)) - 1) := by
      simp [gronwallBound_of_K_ne_0 hdpos.ne']
    rw [hgb] at hFt
    calc f t ≤ c + d * F t := hbound t ht
      _ ≤ c + d * (c / d * (Real.exp (d * (t - a)) - 1)) := by gcongr
      _ = c * Real.exp (d * (t - a)) := by field_simp [hdpos.ne']; ring

lemma norm_exp_add_le_of_exp_bound {n : ℕ} [NeZero n] {A B : Mat n} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ s : ℝ, 0 ≤ s → ‖exp (s • A)‖ ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • (A + B))‖ ≤ C * Real.exp (C * ‖B‖ * t) := by
  have hcont : ContinuousOn (fun s : ℝ => ‖exp (s • (A + B))‖) (Set.Icc 0 t) :=
    (continuous_mat_exp_smul (A + B)).norm.continuousOn
  have h := continuous_gronwall ht hcont (fun _ _ => norm_nonneg _) hC
    (mul_nonneg hC (norm_nonneg B))
    (fun s hs => by
      have hduh : exp (s • (A + B)) = exp (s • A) +
          ∫ u in (0 : ℝ)..s, exp ((s - u) • A) * B * exp (u • (A + B)) := by
        rw [← duhamel_left A B s]; abel
      have hstep1 : ‖exp (s • (A + B))‖ ≤ ‖exp (s • A)‖ +
          ‖∫ u in (0 : ℝ)..s, exp ((s - u) • A) * B * exp (u • (A + B))‖ := by
        rw [hduh]; exact norm_add_le _ _
      have hstep2 : ‖∫ u in (0 : ℝ)..s, exp ((s - u) • A) * B * exp (u • (A + B))‖ ≤
          ∫ u in (0 : ℝ)..s, C * ‖B‖ * ‖exp (u • (A + B))‖ := by
        refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
        refine intervalIntegral.integral_mono_on hs.1 ?_ ?_ fun u hu => ?_
        · exact ((((continuous_mat_exp_smul A).comp (continuous_const.sub continuous_id)).mul
            continuous_const).mul (continuous_mat_exp_smul (A + B))).norm.intervalIntegrable 0 s
        · exact ((continuous_mat_exp_smul (A + B)).norm.const_mul (C * ‖B‖)).intervalIntegrable 0 s
        · calc ‖exp ((s - u) • A) * B * exp (u • (A + B))‖
              ≤ ‖exp ((s - u) • A) * B‖ * ‖exp (u • (A + B))‖ := norm_mul_le _ _
            _ ≤ (‖exp ((s - u) • A)‖ * ‖B‖) * ‖exp (u • (A + B))‖ := by
                gcongr; exact norm_mul_le _ _
            _ ≤ (C * ‖B‖) * ‖exp (u • (A + B))‖ := by
                gcongr; exact hA (s - u) (sub_nonneg.mpr hu.2)
      rw [intervalIntegral.integral_const_mul] at hstep2
      linarith [hA s hs.1]) t ⟨ht, le_rfl⟩
  simpa using h

lemma norm_exp_add_sub_le_of_exp_bound {n : ℕ} [NeZero n] {A B : Mat n} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ s : ℝ, 0 ≤ s → ‖exp (s • A)‖ ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • (A + B)) - exp (t • A)‖ ≤ C ^ 2 * ‖B‖ * t * Real.exp (C * ‖B‖ * t) := by
  rw [duhamel_left A B t]
  refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
  have hle : ∫ u in (0 : ℝ)..t, ‖exp ((t - u) • A) * B * exp (u • (A + B))‖ ≤
      ∫ _ in (0 : ℝ)..t, C ^ 2 * ‖B‖ * Real.exp (C * ‖B‖ * t) := by
    refine intervalIntegral.integral_mono_on ht ?_ intervalIntegrable_const fun u hu => ?_
    · exact ((((continuous_mat_exp_smul A).comp (continuous_const.sub continuous_id)).mul
        continuous_const).mul (continuous_mat_exp_smul (A + B))).norm.intervalIntegrable 0 t
    · calc ‖exp ((t - u) • A) * B * exp (u • (A + B))‖
          ≤ ‖exp ((t - u) • A)‖ * ‖B‖ * ‖exp (u • (A + B))‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ C * ‖B‖ * (C * Real.exp (C * ‖B‖ * u)) := by
            gcongr
            · exact hA (t - u) (sub_nonneg.mpr hu.2)
            · exact norm_exp_add_le_of_exp_bound hC hA hu.1
        _ ≤ C * ‖B‖ * (C * Real.exp (C * ‖B‖ * t)) := by
            gcongr
            exact hu.2
        _ = C ^ 2 * ‖B‖ * Real.exp (C * ‖B‖ * t) := by ring
  simpa [mul_comm, mul_left_comm, mul_assoc] using hle

/-! ### Complexification, eigenvalue lower bounds, and spectral-abscissa decay -/

/-- Entrywise complexification of a real square matrix. -/
def matComplex {n : ℕ} (X : Mat n) : Matrix (Fin n) (Fin n) ℂ :=
  X.map Complex.ofReal

lemma matComplex_exp {n : ℕ} (X : Mat n) :
    matComplex (exp X) = exp (matComplex X) := by
  let f : Mat n →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := matComplex
      map_one' := by ext i j; simp [matComplex, Matrix.one_apply]; split_ifs <;> simp
      map_mul' := fun A B => by ext i j; simp [matComplex, Matrix.mul_apply]
      map_zero' := by ext i j; simp [matComplex]
      map_add' := fun A B => by ext i j; simp [matComplex]
      commutes' := fun r => by
        ext i j; simp [matComplex, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
        split_ifs <;> simp }
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat n)
  let := NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin n) (Fin n) ℂ)
  have hcont : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  have h1 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • f (X ^ k)) (f (exp X)) := by
    have hh := (exp_series_hasSum_exp' (𝕂 := ℝ) X).map f.toLinearMap.toAddMonoidHom hcont
    exact hh.congr_fun fun k => by
      change (k.factorial : ℝ)⁻¹ • f (X ^ k) = f ((k.factorial : ℝ)⁻¹ • X ^ k)
      rw [map_smul]
  have h2 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (f X) ^ k) (exp (f X)) :=
    exp_series_hasSum_exp' (𝕂 := ℝ) (f X)
  have hpow : ∀ k : ℕ, f (X ^ k) = (f X) ^ k := fun k => map_pow f X k
  simp_rw [hpow] at h1
  exact h1.unique h2

lemma matComplex_smul_real {n : ℕ} (t : ℝ) (X : Mat n) :
    matComplex (t • X) = (t : ℂ) • matComplex X := by
  ext i j; simp [matComplex]

lemma matComplex_mulVec_ofReal {n : ℕ} (X : Mat n) (v : Fin n → ℂ) (i : Fin n) :
    (matComplex X *ᵥ v) i =
      ((X *ᵥ (fun j => (v j).re)) i : ℂ) +
        Complex.I * ((X *ᵥ (fun j => (v j).im)) i : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, matComplex, Matrix.map_apply,
    Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply Complex.ext <;> simp

lemma gelfandRadius_exp_ge_of_mem_eigenvalues {n : ℕ} [NeZero n] (X : Mat n) {z : ℂ}
    (hz : z ∈ eigenvalues X) {t : ℝ} (_ht : 0 ≤ t) :
    Real.exp (t * z.re) ≤ gelfandRadius (toCLM (exp (t • X))) := by
  have heig : Module.End.HasEigenvalue (matComplex X).toLin' z := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum]
    change z ∈ spectrum ℂ ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)) (matComplex X))
    rwa [AlgEquiv.spectrum_eq]
  obtain ⟨v, hv_mem, hv_ne⟩ := heig.exists_hasEigenvector
  have hXv : matComplex X *ᵥ v = z • v := by
    have := Module.End.mem_eigenspace_iff.mp hv_mem
    simpa [Matrix.toLin'_apply] using this
  have hpow : ∀ k : ℕ, (matComplex X) ^ k *ᵥ v = z ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hXv, smul_smul, pow_succ]
  have hexp_v : exp ((t : ℂ) • matComplex X) *ᵥ v = Complex.exp (t * z) • v := by
    let := NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin n) (Fin n) ℂ)
    let evalv : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ) :=
      ({ toFun := fun M => M *ᵥ v
         map_add' := fun M N => Matrix.add_mulVec M N v
         map_smul' := fun c M => Matrix.smul_mulVec c M v } :
        Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin n → ℂ)).toContinuousLinearMap
    have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • matComplex X)).map
      evalv.toLinearMap.toAddMonoidHom evalv.continuous
    have h1' : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * (t * z) ^ k) • v)
        (exp ((t : ℂ) • matComplex X) *ᵥ v) := by
      refine h1.congr_fun fun k => ?_
      change ((k.factorial : ℂ)⁻¹ * ((t : ℂ) * z) ^ k) • v =
        ((k.factorial : ℂ)⁻¹ • ((t : ℂ) • matComplex X) ^ k) *ᵥ v
      rw [Matrix.smul_mulVec, smul_pow, Matrix.smul_mulVec, hpow k, smul_smul, smul_smul, mul_pow,
        mul_assoc]
    have h2 : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * (t * z) ^ k) • v)
        (Complex.exp (t * z) • v) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact ((exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) * z)).smul_const v).congr_fun fun k => by
        simp [smul_eq_mul]
    exact h1'.unique h2
  have hmap_mul : ∀ A B : Mat n, matComplex (A * B) = matComplex A * matComplex B := by
    intro A B; ext i j; simp [matComplex, Matrix.mul_apply]
  have hm1 : matComplex (exp (t • X)) *ᵥ v = Complex.exp ((t : ℂ) * z) • v := by
    rw [matComplex_exp, matComplex_smul_real]; exact hexp_v
  have hpow_v : ∀ m : ℕ,
      matComplex ((exp (t • X)) ^ m) *ᵥ v = (Complex.exp ((t : ℂ) * z)) ^ m • v := by
    intro m
    induction m with
    | zero =>
      have h1 : matComplex (1 : Mat n) = 1 := by
        ext i j; simp [matComplex, Matrix.one_apply]; split_ifs <;> simp
      simp [h1]
    | succ m ih =>
      rw [pow_succ', hmap_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hm1,
        smul_smul, pow_succ]
  let u : Fin n → ℝ := fun j => (v j).re
  let y : Fin n → ℝ := fun j => (v j).im
  let wu : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  let wy : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  have hpos_v : 0 < ‖wu‖ ^ 2 + ‖wy‖ ^ 2 := by
    by_contra h0
    push Not at h0
    have hu0 : wu = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg wu, norm_nonneg wy])
    have hy0 : wy = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg wu, norm_nonneg wy])
    apply hv_ne
    ext j
    apply Complex.ext
    · exact congrFun (congrArg WithLp.ofLp hu0) j
    · exact congrFun (congrArg WithLp.ofLp hy0) j
  have hnorm_sq_eq : ∀ w : Fin n → ℂ,
      ‖WithLp.toLp 2 (fun j => (w j).re)‖ ^ 2 + ‖WithLp.toLp 2 (fun j => (w j).im)‖ ^ 2 =
        ∑ j : Fin n, ‖w j‖ ^ 2 := by
    intro w
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hbd_pow : ∀ m : ℕ, 0 < m →
      Real.exp ((m : ℝ) * (t * z.re)) ^ 2 * (‖wu‖ ^ 2 + ‖wy‖ ^ 2) ≤
        2 * ‖toCLM (exp (t • X)) ^ m‖ ^ 2 * (‖wu‖ ^ 2 + ‖wy‖ ^ 2) := by
    intro m _
    let M : Mat n := (exp (t • X)) ^ m
    have hsplit_re : (fun j => ((matComplex M *ᵥ v) j).re) = M *ᵥ u := by
      ext j; rw [matComplex_mulVec_ofReal]; simp [u]
    have hsplit_im : (fun j => ((matComplex M *ᵥ v) j).im) = M *ᵥ y := by
      ext j; rw [matComplex_mulVec_ofReal]; simp [y]
    have hlhs : ‖WithLp.toLp 2 (M *ᵥ u)‖ ^ 2 + ‖WithLp.toLp 2 (M *ᵥ y)‖ ^ 2 =
        Real.exp ((m : ℝ) * (t * z.re)) ^ 2 * (‖wu‖ ^ 2 + ‖wy‖ ^ 2) := by
      rw [← hsplit_re, ← hsplit_im, hnorm_sq_eq, hpow_v m]
      have hsum_v : ‖wu‖ ^ 2 + ‖wy‖ ^ 2 = ∑ j : Fin n, ‖v j‖ ^ 2 := hnorm_sq_eq v
      rw [hsum_v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_exp, mul_pow]
      have hre : ((t : ℂ) * z).re = t * z.re := by simp
      rw [hre, ← Real.exp_nat_mul]
    have hMu : ‖WithLp.toLp 2 (M *ᵥ u)‖ ≤ ‖toCLM M‖ * ‖wu‖ := (toCLM M).le_opNorm wu
    have hMy : ‖WithLp.toLp 2 (M *ᵥ y)‖ ≤ ‖toCLM M‖ * ‖wy‖ := (toCLM M).le_opNorm wy
    rw [← hlhs, ← toCLM_pow]
    have h1 : ‖WithLp.toLp 2 (M *ᵥ u)‖ ^ 2 ≤ ‖toCLM M‖ ^ 2 * ‖wu‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hMu 2
    have h2 : ‖WithLp.toLp 2 (M *ᵥ y)‖ ^ 2 ≤ ‖toCLM M‖ ^ 2 * ‖wy‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hMy 2
    linarith [mul_nonneg (sq_nonneg ‖toCLM M‖) (add_nonneg (sq_nonneg ‖wu‖) (sq_nonneg ‖wy‖))]
  by_contra hlt
  push Not at hlt
  let r' := (gelfandRadius (toCLM (exp (t • X))) + Real.exp (t * z.re)) / 2
  have hgr_lt : gelfandRadius (toCLM (exp (t • X))) < r' := by
    simp only [r']; linarith
  have hr'_lt : r' < Real.exp (t * z.re) := by
    simp only [r']; linarith
  have hr'_pos : 0 < r' := lt_of_le_of_lt (gelfandRadius_nonneg _) hgr_lt
  have hpow_le : ∀ᶠ m : ℕ in atTop, ‖toCLM (exp (t • X)) ^ m‖ ≤ r' ^ m := by
    have htend := tendsto_gelfandRadius (toCLM (exp (t • X)))
    filter_upwards [htend.eventually (gt_mem_nhds hgr_lt), eventually_gt_atTop (0 : ℕ)] with m hm hm0
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    have hpow_m := Real.rpow_le_rpow (by positivity) hm.le (Nat.cast_nonneg m)
    rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hm_ne, Real.rpow_one,
      Real.rpow_natCast] at hpow_m
    exact hpow_m
  have hratio : Tendsto (fun m : ℕ => (Real.exp (t * z.re) / r') ^ (2 * m)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by rw [one_lt_div hr'_pos]; exact hr'_lt)).comp
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩)
  obtain ⟨m, hm0, hmp, hmb⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hpow_le.and (hratio.eventually (eventually_gt_atTop (2 : ℝ))))).exists
  have hb := hbd_pow m hm0
  have hb' : Real.exp ((m : ℝ) * (t * z.re)) ^ 2 ≤ 2 * ‖toCLM (exp (t • X)) ^ m‖ ^ 2 :=
    le_of_mul_le_mul_right hb hpos_v
  have hb'' : Real.exp ((m : ℝ) * (t * z.re)) ^ 2 ≤ 2 * (r' ^ m) ^ 2 :=
    hb'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hmp 2) (by norm_num))
  rw [Real.exp_nat_mul, ← pow_mul, ← pow_mul, mul_comm m 2] at hb''
  have hdiv : (Real.exp (t * z.re) / r') ^ (2 * m) ≤ 2 := by
    rw [div_pow, div_le_iff₀ (pow_pos hr'_pos _)]
    exact hb''
  exact not_lt_of_ge hdiv hmb

/-- On a single real square matrix whose eigenvalues all have real part `< r`,
the matrix exponential decays at rate `r`. -/
lemma norm_exp_le_of_spectralAbscissa {n : ℕ} [NeZero n] (X : Mat n) {r : ℝ}
    (hr : ∀ z ∈ eigenvalues X, z.re < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ‖exp (t • X)‖ ≤ C * Real.exp (r * t) := by
  let Xc : Matrix (Fin n) (Fin n) ℂ := matComplex X
  let L : Module.End ℂ (Fin n → ℂ) := Xc.toLin'
  have hgen := Module.End.iSup_maxGenEigenspace_eq_top L
  have hvec : ∀ μ : ℂ, μ ∈ eigenvalues X →
      ∀ v ∈ L.maxGenEigenspace μ,
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
          ‖WithLp.toLp 2 (exp ((t : ℂ) • Xc) *ᵥ v)‖ ≤ C * Real.exp (r * t) := by
    intro μ hμ v hv
    have hμr : 0 < r - μ.re := sub_pos.mpr (hr μ hμ)
    rw [Module.End.mem_maxGenEigenspace] at hv
    obtain ⟨k, hk⟩ := hv
    let N : Matrix (Fin n) (Fin n) ℂ := Xc - μ • (1 : Matrix (Fin n) (Fin n) ℂ)
    have hNv : N ^ k *ᵥ v = 0 := by
      have : ((L - μ • 1) ^ k) v = N ^ k *ᵥ v := by
        clear hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', ← Matrix.mulVec_mulVec]
          show Xc *ᵥ (N ^ k *ᵥ v) - μ • (N ^ k *ᵥ v) = N *ᵥ (N ^ k *ᵥ v)
          rw [show N = Xc - μ • 1 from rfl, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rwa [← this]
    have hsplit : ∀ t : ℝ, exp ((t : ℂ) • Xc) *ᵥ v =
        Complex.exp ((t : ℂ) * μ) •
          ∑ j ∈ Finset.range k, ((j.factorial : ℂ)⁻¹ * (t : ℂ) ^ j) • (N ^ j *ᵥ v) := by
      intro t
      let := NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin n) (Fin n) ℂ)
      have hcomm : Commute (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ((t : ℂ) • N) :=
        Commute.smul_left (Commute.one_left _) _
      have heq : (t : ℂ) • Xc = ((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • N := by
        ext i j; simp [N, sub_eq_add_neg]; ring
      rw [heq, exp_add_of_commute hcomm]
      have hsc : exp (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
          Complex.exp ((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        rw [Complex.exp_eq_exp_ℂ, ← Algebra.algebraMap_eq_smul_one,
          ← Algebra.algebraMap_eq_smul_one, algebraMap_exp_comm]
      rw [hsc, smul_mul_assoc, Matrix.one_mul, Matrix.smul_mulVec]
      congr 1
      let evalv : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ) :=
        ({ toFun := fun M => M *ᵥ v
           map_add' := fun M₁ M₂ => Matrix.add_mulVec M₁ M₂ v
           map_smul' := fun c M => Matrix.smul_mulVec c M v } :
          Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin n → ℂ)).toContinuousLinearMap
      have hsum := (exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • N)).map
        evalv.toLinearMap.toAddMonoidHom evalv.continuous
      have hfin : HasSum (fun j : ℕ => evalv ((j.factorial : ℂ)⁻¹ • ((t : ℂ) • N) ^ j))
          (∑ j ∈ Finset.range k, ((j.factorial : ℂ)⁻¹ * (t : ℂ) ^ j) • (N ^ j *ᵥ v)) := by
        refine (hasSum_sum_of_ne_finset_zero (s := Finset.range k) fun j hj => ?_).congr_fun ?_
        · simp only [Finset.mem_range, not_lt] at hj
          have : N ^ j *ᵥ v = 0 := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
            rw [add_comm, pow_add, ← Matrix.mulVec_mulVec, hNv, Matrix.mulVec_zero]
          simp [this]
        · intro j
          change ((j.factorial : ℂ)⁻¹ • ((t : ℂ) • N) ^ j) *ᵥ v =
            ((j.factorial : ℂ)⁻¹ * (t : ℂ) ^ j) • (N ^ j *ᵥ v)
          rw [Matrix.smul_mulVec, smul_pow, Matrix.smul_mulVec, smul_smul]
      exact hsum.unique hfin
    have hpoly : ∀ j : ℕ, ∃ Cj : ℝ, 0 < Cj ∧ ∀ t : ℝ, 0 ≤ t →
        t ^ j ≤ Cj * Real.exp ((r - μ.re) * t) := by
      intro j
      have hlim := (isLittleO_pow_exp_pos_mul_atTop j hμr).bound zero_lt_one
      obtain ⟨T, hT⟩ := eventually_atTop.mp hlim
      refine ⟨max (max 1 (T ^ j)) 1, by positivity, fun t ht => ?_⟩
      by_cases hle : t ≤ T
      · calc t ^ j ≤ T ^ j := pow_le_pow_left₀ ht hle j
          _ ≤ max (max 1 (T ^ j)) 1 * 1 := by
              rw [mul_one]; exact le_trans (le_max_right _ _) (le_max_left _ _)
          _ ≤ max (max 1 (T ^ j)) 1 * Real.exp ((r - μ.re) * t) := by
              gcongr; exact Real.one_le_exp (mul_nonneg hμr.le ht)
      · have htT : T ≤ t := le_of_not_ge hle
        have hbd := hT t htT
        simp only [one_mul, Real.norm_of_nonneg (pow_nonneg ht j),
          Real.norm_of_nonneg (Real.exp_pos _).le] at hbd
        calc t ^ j ≤ 1 * Real.exp ((r - μ.re) * t) := by rwa [one_mul]
          _ ≤ max (max 1 (T ^ j)) 1 * Real.exp ((r - μ.re) * t) := by
              gcongr; exact le_max_right _ _
    choose Cj hCj hCj_bd using hpoly
    refine ⟨1 + ∑ j ∈ Finset.range k, (j.factorial : ℝ)⁻¹ * Cj j *
      ‖WithLp.toLp 2 (N ^ j *ᵥ v)‖,
      add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (by positivity) (hCj j).le) (norm_nonneg _)),
      fun t ht => ?_⟩
    rw [hsplit t, WithLp.toLp_smul, norm_smul, Complex.norm_exp]
    have hre : ((t : ℂ) * μ).re = t * μ.re := by simp
    rw [hre]
    have hsum_bd : ‖WithLp.toLp 2 (∑ j ∈ Finset.range k,
          ((j.factorial : ℂ)⁻¹ * (t : ℂ) ^ j) • (N ^ j *ᵥ v))‖ ≤
        (1 + ∑ j ∈ Finset.range k, (j.factorial : ℝ)⁻¹ * Cj j *
          ‖WithLp.toLp 2 (N ^ j *ᵥ v)‖) * Real.exp ((r - μ.re) * t) := by
      calc ‖WithLp.toLp 2 (∑ j ∈ Finset.range k,
              ((j.factorial : ℂ)⁻¹ * (t : ℂ) ^ j) • (N ^ j *ᵥ v))‖
          = ‖∑ j ∈ Finset.range k,
              ((j.factorial : ℂ)⁻¹ * (t : ℂ) ^ j) • WithLp.toLp 2 (N ^ j *ᵥ v)‖ := by
            congr 1; ext i; simp
        _ ≤ ∑ j ∈ Finset.range k,
              ‖((j.factorial : ℂ)⁻¹ * (t : ℂ) ^ j) • WithLp.toLp 2 (N ^ j *ᵥ v)‖ :=
            norm_sum_le _ _
        _ = ∑ j ∈ Finset.range k,
              (j.factorial : ℝ)⁻¹ * t ^ j * ‖WithLp.toLp 2 (N ^ j *ᵥ v)‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
              Complex.norm_real, Real.norm_of_nonneg ht]
        _ ≤ ∑ j ∈ Finset.range k,
              (j.factorial : ℝ)⁻¹ * (Cj j * Real.exp ((r - μ.re) * t)) *
                ‖WithLp.toLp 2 (N ^ j *ᵥ v)‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            gcongr; exact hCj_bd j t ht
        _ = (∑ j ∈ Finset.range k, (j.factorial : ℝ)⁻¹ * Cj j *
              ‖WithLp.toLp 2 (N ^ j *ᵥ v)‖) * Real.exp ((r - μ.re) * t) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ _ := by gcongr; linarith
    calc Real.exp (t * μ.re) * _
        ≤ Real.exp (t * μ.re) * ((1 + ∑ j ∈ Finset.range k, (j.factorial : ℝ)⁻¹ * Cj j *
            ‖WithLp.toLp 2 (N ^ j *ᵥ v)‖) * Real.exp ((r - μ.re) * t)) := by gcongr
      _ = (1 + ∑ j ∈ Finset.range k, (j.factorial : ℝ)⁻¹ * Cj j *
            ‖WithLp.toLp 2 (N ^ j *ᵥ v)‖) * Real.exp (r * t) := by
          rw [mul_left_comm, ← Real.exp_add]; ring_nf
  -- Combine over the standard basis by decomposing each basis vector into generalized eigenvectors
  have hbasis_vec : ∀ w : Fin n → ℂ, ∃ Cw : ℝ, 0 < Cw ∧ ∀ t : ℝ, 0 ≤ t →
      ‖WithLp.toLp 2 (exp ((t : ℂ) • Xc) *ᵥ w)‖ ≤ Cw * Real.exp (r * t) := by
    intro w
    have hmem : w ∈ ⨆ μ : ℂ, L.maxGenEigenspace μ := by
      rw [hgen]; trivial
    induction hmem using Submodule.iSup_induction' with
    | mem μ v hv =>
      by_cases hμ : μ ∈ eigenvalues X
      · exact hvec μ hμ v hv
      · have hbot : v = 0 := by
          by_contra hv0
          have : L.HasEigenvalue μ := by
            obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace L μ v).mp hv
            have hne : ∃ k : ℕ, ((L - μ • 1) ^ k) v = 0 := ⟨k, hk⟩
            let k₀ := Nat.find hne
            have hk₀ : ((L - μ • 1) ^ k₀) v = 0 := Nat.find_spec hne
            have hk₀_pos : 0 < k₀ := by
              by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0] at hk₀
              exact hv0 (by simpa using hk₀)
            refine Module.End.hasEigenvalue_of_hasEigenvector
              (x := ((L - μ • 1) ^ (k₀ - 1)) v) ⟨?_, Nat.find_min hne (by omega)⟩
            rw [Module.End.mem_eigenspace_iff]
            have := hk₀
            rw [show k₀ = (k₀ - 1) + 1 by omega, pow_succ', mul_apply_eq_comp] at this
            simpa [sub_eq_zero] using this
          exact hμ (by
            rw [Module.End.hasEigenvalue_iff_mem_spectrum] at this
            change μ ∈ spectrum ℂ ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)) Xc) at this
            rwa [AlgEquiv.spectrum_eq] at this)
        exact ⟨1, zero_lt_one, fun t _ => by simp [hbot]; positivity⟩
    | zero => exact ⟨1, zero_lt_one, fun t _ => by simp; positivity⟩
    | add v₁ v₂ _ _ ih₁ ih₂ =>
      obtain ⟨C₁, hC₁, hbd₁⟩ := ih₁
      obtain ⟨C₂, hC₂, hbd₂⟩ := ih₂
      refine ⟨C₁ + C₂, by positivity, fun t ht => ?_⟩
      calc ‖WithLp.toLp 2 (exp ((t : ℂ) • Xc) *ᵥ (v₁ + v₂))‖
          = ‖WithLp.toLp 2 (exp ((t : ℂ) • Xc) *ᵥ v₁) +
              WithLp.toLp 2 (exp ((t : ℂ) • Xc) *ᵥ v₂)‖ := by
            congr 1; simp [Matrix.mulVec_add]
        _ ≤ _ := norm_add_le _ _
        _ ≤ C₁ * Real.exp (r * t) + C₂ * Real.exp (r * t) := add_le_add (hbd₁ t ht) (hbd₂ t ht)
        _ = (C₁ + C₂) * Real.exp (r * t) := by ring
  choose Ci hCi hCi_bd using fun i : Fin n => hbasis_vec (Pi.single i (1 : ℂ))
  refine ⟨1 + ∑ i : Fin n, Ci i,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hCi i).le),
    fun t ht => ?_⟩
  rw [← norm_toCLM]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => (hCi i).le))
      (Real.exp_pos _).le) fun x => ?_
  have hx : exp (t • X) *ᵥ WithLp.ofLp x =
      ∑ i : Fin n, (WithLp.ofLp x i) • (exp (t • X) *ᵥ Pi.single i (1 : ℝ)) := by
    have : WithLp.ofLp x = ∑ i : Fin n, (WithLp.ofLp x i) • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [this]
    simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
  have hcol : ∀ i : Fin n,
      ‖WithLp.toLp 2 (exp (t • X) *ᵥ Pi.single i (1 : ℝ))‖ ≤ Ci i * Real.exp (r * t) := by
    intro i
    have hnorm_eq : ‖WithLp.toLp 2 (exp (t • X) *ᵥ Pi.single i (1 : ℝ))‖ =
        ‖WithLp.toLp 2 (exp ((t : ℂ) • Xc) *ᵥ Pi.single i (1 : ℂ))‖ := by
      have hvec_eq : exp ((t : ℂ) • Xc) *ᵥ Pi.single i (1 : ℂ) =
          fun j => ((exp (t • X) *ᵥ Pi.single i (1 : ℝ)) j : ℂ) := by
        rw [← matComplex_smul_real, ← matComplex_exp]
        ext j; simp [Matrix.mulVec, dotProduct, matComplex, Pi.single_apply]
      rw [hvec_eq]
      simp [EuclideanSpace.norm_eq]
    rw [hnorm_eq]
    exact hCi_bd i t ht
  calc ‖toCLM (exp (t • X)) x‖
      = ‖WithLp.toLp 2 (exp (t • X) *ᵥ WithLp.ofLp x)‖ := rfl
    _ = ‖∑ i : Fin n, (WithLp.ofLp x i) • WithLp.toLp 2 (exp (t • X) *ᵥ Pi.single i (1 : ℝ))‖ := by
        rw [hx]; congr 1; ext j; simp
    _ ≤ ∑ i : Fin n, |WithLp.ofLp x i| * ‖WithLp.toLp 2 (exp (t • X) *ᵥ Pi.single i (1 : ℝ))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, ‖x‖ * (Ci i * Real.exp (r * t)) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul ?_ (hcol i) (norm_nonneg _) (norm_nonneg _)
        have hproj_le : |WithLp.ofLp x i| ≤ ‖x‖ := by
          rw [← Real.norm_eq_abs]
          exact PiLp.norm_apply_le x i
        exact hproj_le
    _ ≤ (1 + ∑ i : Fin n, Ci i) * Real.exp (r * t) * ‖x‖ := by
        have hsum_eq : ∑ i : Fin n, ‖x‖ * (Ci i * Real.exp (r * t)) =
            (∑ i : Fin n, Ci i) * Real.exp (r * t) * ‖x‖ := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum_eq]; gcongr; linarith

/-! ### Uniform compactness (`T`-step) exponential bounds -/

lemma uniform_exp_bound_of_compact {α : Type*} [TopologicalSpace α] {n : ℕ} [NeZero n]
    {S : Set α} (hS : IsCompact S) {f : α → Mat n} (hf : ContinuousOn f S) {r : ℝ}
    (hr : ∀ x ∈ S, ∀ z ∈ eigenvalues (f x), z.re < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → ‖exp (t • f x)‖ ≤ C * Real.exp (r * t) := by
  have hloc : ∀ x ∈ S, ∃ U : Set α, IsOpen U ∧ x ∈ U ∧
      ∃ Cx : ℝ, 0 < Cx ∧ ∀ y ∈ U ∩ S, ∀ t : ℝ, 0 ≤ t → ‖exp (t • f y)‖ ≤ Cx * Real.exp (r * t) := by
    intro x hx
    obtain ⟨C₀, hC₀, hbd⟩ := norm_exp_le_of_spectralAbscissa (f x) (hr x hx)
    -- Choose T > 0 large enough that C₀ * exp ((r' - r) * T) < 1, i.e., pick a slightly smaller r'
    have hfin : (eigenvalues (f x)).Finite := by
      have : eigenvalues (f x) = {z : ℂ | (matComplex (f x)).charpoly.IsRoot z} := by
        ext z; exact Matrix.mem_spectrum_iff_isRoot_charpoly
      rw [this]
      exact (Matrix.charpoly_monic _).ne_zero |> Polynomial.finite_setOfPred_isRoot
    have hgap : ∃ r' : ℝ, r' < r ∧ ∀ z ∈ eigenvalues (f x), z.re < r' := by
      by_cases hemp : (eigenvalues (f x)).Nonempty
      · let img : Finset ℝ := hfin.toFinset.image Complex.re
        let m : ℝ := img.max' (by
          obtain ⟨z, hz⟩ := hemp
          exact ⟨z.re, Finset.mem_image.mpr ⟨z, hfin.mem_toFinset.mpr hz, rfl⟩⟩)
        have hmr : m < r := by
          obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp (Finset.max'_mem img _)
          change img.max' _ < r
          rw [← hze]
          exact hr x hx z (hfin.mem_toFinset.mp hz)
        refine ⟨(m + r) / 2, by linarith, fun z hz => ?_⟩
        have hzm : z.re ≤ m := Finset.le_max' img z.re (Finset.mem_image.mpr ⟨z, hfin.mem_toFinset.mpr hz, rfl⟩)
        linarith
      · exact ⟨r - 1, by linarith, fun z hz => (hemp ⟨z, hz⟩).elim⟩
    obtain ⟨r', hr'lt, hr'⟩ := hgap
    obtain ⟨C₁, hC₁, hbd₁⟩ := norm_exp_le_of_spectralAbscissa (f x) hr'
    have hT : ∃ T : ℝ, 0 < T ∧ C₁ * Real.exp (r' * T) < Real.exp (r * T) := by
      have hpos : 0 < r - r' := sub_pos.mpr hr'lt
      have hlim := Real.tendsto_exp_atTop.eventually (eventually_gt_atTop C₁)
      obtain ⟨T, hT1, hT2⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        ((Filter.Tendsto.const_mul_atTop hpos tendsto_id).eventually hlim)).exists
      refine ⟨T, hT1, ?_⟩
      calc C₁ * Real.exp (r' * T)
          < Real.exp ((r - r') * T) * Real.exp (r' * T) :=
            mul_lt_mul_of_pos_right hT2 (Real.exp_pos _)
        _ = Real.exp (r * T) := by rw [← Real.exp_add]; ring_nf
    obtain ⟨T, hTpos, hTlt⟩ := hT
    have hstep_lt : ‖exp (T • f x)‖ < Real.exp (r * T) := (hbd₁ T hTpos.le).trans_lt hTlt
    let B := ‖f x‖ + 1
    let := NormedAlgebra.restrictScalars ℚ ℝ (Mat n)
    have hcont1 : ContinuousOn (fun y => ‖exp (T • f y)‖) S :=
      (NormedSpace.exp_continuous.comp_continuousOn (hf.const_smul T)).norm
    have hcont2 : ContinuousOn (fun y => ‖f y‖) S := hf.norm
    have hnhd1 : ∀ᶠ y in 𝓝[S] x, ‖exp (T • f y)‖ < Real.exp (r * T) :=
      (hcont1.continuousWithinAt hx).eventually (Iio_mem_nhds hstep_lt)
    have hnhd2 : ∀ᶠ y in 𝓝[S] x, ‖f y‖ < B :=
      (hcont2.continuousWithinAt hx).eventually (Iio_mem_nhds (by linarith))
    obtain ⟨U, hUopen, hxU, hUsub⟩ := mem_nhdsWithin.mp (hnhd1.and hnhd2)
    refine ⟨U, hUopen, hxU, Real.exp ((B + |r|) * T), Real.exp_pos _, fun y hy t ht => ?_⟩
    have ⟨hy1, hy2⟩ := hUsub hy
    let k : ℕ := ⌊t / T⌋₊
    let s : ℝ := t - (k : ℝ) * T
    have hs0 : 0 ≤ s := by
      have : (k : ℝ) ≤ t / T := Nat.floor_le (div_nonneg ht hTpos.le)
      have := mul_le_mul_of_nonneg_right this hTpos.le
      rw [div_mul_cancel₀ _ hTpos.ne'] at this
      linarith
    have hsT : s ≤ T := by
      have : t / T < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
      have := mul_lt_mul_of_pos_right this hTpos
      rw [div_mul_cancel₀ _ hTpos.ne'] at this
      linarith
    have hsplit : t = s + (k : ℝ) * T := by ring
    rw [hsplit, mat_exp_add_smul, mat_exp_nat_mul]
    calc ‖exp (s • f y) * exp (T • f y) ^ k‖
        ≤ ‖exp (s • f y)‖ * ‖exp (T • f y) ^ k‖ := norm_mul_le _ _
      _ ≤ Real.exp (B * s) * (‖exp (T • f y)‖ ^ k) :=
          mul_le_mul (SwitchedDAE.norm_time_exp_le (f y) hs0 hy2.le) (norm_pow_le _ k)
            (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (B * T) * ((Real.exp (r * T)) ^ k) := by
          gcongr
      _ = Real.exp (B * T + r * ((k : ℝ) * T)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((B + |r|) * T) * Real.exp (r * (s + (k : ℝ) * T)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h1 : -|r| * s ≤ r * s := by
            have := neg_abs_le r
            nlinarith
          have h2 : -|r| * T ≤ -|r| * s := by nlinarith [abs_nonneg r]
          nlinarith
  choose U hUopen hxU Cx hCx hCx_bd using fun x : S => hloc x.val x.property
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover (fun x : S => U x) (fun x => hUopen x)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  refine ⟨1 + ∑ x ∈ F, Cx x, add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun x _ => (hCx x).le), fun y hy t ht => ?_⟩
  obtain ⟨x, hxF, hyU⟩ := Set.mem_iUnion₂.mp (hF hy)
  calc ‖exp (t • f y)‖ ≤ Cx x * Real.exp (r * t) := hCx_bd x y ⟨hyU, hy⟩ t ht
    _ ≤ (1 + ∑ x' ∈ F, Cx x') * Real.exp (r * t) := by
        gcongr
        have : Cx x ≤ ∑ x' ∈ F, Cx x' :=
          Finset.single_le_sum (fun x' _ => (hCx x').le) hxF
        linarith

lemma uniform_exp_bound_perturbed_of_compact {α : Type*} [TopologicalSpace α] {n : ℕ} [NeZero n]
    {S : Set α} (hS : IsCompact S) {f g : α → Mat n}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) {r : ℝ}
    (hr : ∀ x ∈ S, ∀ z ∈ eigenvalues (f x), z.re < r) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ x ∈ S, ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
      ∀ t : ℝ, 0 ≤ t → ‖exp (t • (f x + ε • g x))‖ ≤ C * Real.exp (r * t) := by
  have hloc : ∀ x ∈ S, ∃ U : Set α, IsOpen U ∧ x ∈ U ∧ ∃ δx : ℝ, 0 < δx ∧
      ∃ Cx : ℝ, 0 < Cx ∧ ∀ y ∈ U ∩ S, ∀ ε : ℝ, 0 ≤ ε → ε ≤ δx →
        ∀ t : ℝ, 0 ≤ t → ‖exp (t • (f y + ε • g y))‖ ≤ Cx * Real.exp (r * t) := by
    intro x hx
    have hfin : (eigenvalues (f x)).Finite := by
      have : eigenvalues (f x) = {z : ℂ | (matComplex (f x)).charpoly.IsRoot z} := by
        ext z; exact Matrix.mem_spectrum_iff_isRoot_charpoly
      rw [this]
      exact (Matrix.charpoly_monic _).ne_zero |> Polynomial.finite_setOfPred_isRoot
    have hgap : ∃ r' : ℝ, r' < r ∧ ∀ z ∈ eigenvalues (f x), z.re < r' := by
      by_cases hemp : (eigenvalues (f x)).Nonempty
      · let img : Finset ℝ := hfin.toFinset.image Complex.re
        let m : ℝ := img.max' (by
          obtain ⟨z, hz⟩ := hemp
          exact ⟨z.re, Finset.mem_image.mpr ⟨z, hfin.mem_toFinset.mpr hz, rfl⟩⟩)
        have hmr : m < r := by
          obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp (Finset.max'_mem img _)
          change img.max' _ < r
          rw [← hze]
          exact hr x hx z (hfin.mem_toFinset.mp hz)
        refine ⟨(m + r) / 2, by linarith, fun z hz => ?_⟩
        have hzm : z.re ≤ m := Finset.le_max' img z.re (Finset.mem_image.mpr ⟨z, hfin.mem_toFinset.mpr hz, rfl⟩)
        linarith
      · exact ⟨r - 1, by linarith, fun z hz => (hemp ⟨z, hz⟩).elim⟩
    obtain ⟨r', hr'lt, hr'⟩ := hgap
    obtain ⟨C₁, hC₁, hbd₁⟩ := norm_exp_le_of_spectralAbscissa (f x) hr'
    have hT : ∃ T : ℝ, 0 < T ∧ C₁ * Real.exp (r' * T) < Real.exp (r * T) := by
      have hpos : 0 < r - r' := sub_pos.mpr hr'lt
      have hlim := Real.tendsto_exp_atTop.eventually (eventually_gt_atTop C₁)
      obtain ⟨T, hT1, hT2⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        ((Filter.Tendsto.const_mul_atTop hpos tendsto_id).eventually hlim)).exists
      refine ⟨T, hT1, ?_⟩
      calc C₁ * Real.exp (r' * T)
          < Real.exp ((r - r') * T) * Real.exp (r' * T) :=
            mul_lt_mul_of_pos_right hT2 (Real.exp_pos _)
        _ = Real.exp (r * T) := by rw [← Real.exp_add]; ring_nf
    obtain ⟨T, hTpos, hTlt⟩ := hT
    let := NormedAlgebra.restrictScalars ℚ ℝ (Mat n)
    let hfg : α × ℝ → Mat n := fun p => f p.1 + p.2 • g p.1
    have hstep_lt : ‖exp (T • hfg (x, 0))‖ < Real.exp (r * T) := by
      simpa [hfg] using (hbd₁ T hTpos.le).trans_lt hTlt
    let B := ‖f x‖ + ‖g x‖ + 1
    have hcont_fg : ContinuousOn hfg (S ×ˢ Set.univ) :=
      ContinuousOn.add (hf.comp continuous_fst.continuousOn (fun _ hp => hp.1))
        (ContinuousOn.smul continuous_snd.continuousOn
          (hg.comp continuous_fst.continuousOn (fun _ hp => hp.1)))
    have hcont_exp : Continuous (fun M : Mat n => ‖exp (T • M)‖) :=
      (NormedSpace.exp_continuous.comp
        (continuous_smul.comp (continuous_const.prodMk continuous_id))).norm
    have hcont1 : ContinuousOn (fun p : α × ℝ => ‖exp (T • hfg p)‖) (S ×ˢ Set.univ) :=
      hcont_exp.comp_continuousOn hcont_fg
    have hcont2 : ContinuousOn (fun p : α × ℝ => ‖hfg p‖) (S ×ˢ Set.univ) := hcont_fg.norm
    have hnhd1 : ∀ᶠ p in 𝓝[S ×ˢ Set.univ] (x, (0 : ℝ)), ‖exp (T • hfg p)‖ < Real.exp (r * T) :=
      (hcont1.continuousWithinAt ⟨hx, trivial⟩).eventually (Iio_mem_nhds hstep_lt)
    have hnhd2 : ∀ᶠ p in 𝓝[S ×ˢ Set.univ] (x, (0 : ℝ)), ‖hfg p‖ < B :=
      (hcont2.continuousWithinAt ⟨hx, trivial⟩).eventually
        (Iio_mem_nhds (show ‖hfg (x, 0)‖ < B by simp [hfg, B]; linarith [norm_nonneg (g x)]))
    obtain ⟨W, hWopen, hxW, hWsub⟩ := mem_nhdsWithin.mp (hnhd1.and hnhd2)
    rw [isOpen_prod_iff] at hWopen
    obtain ⟨U, V, hUopen, hVopen, hxU, h0V, hUVsub⟩ := hWopen x 0 hxW
    obtain ⟨δx, hδx, hball⟩ := Metric.isOpen_iff.mp hVopen 0 h0V
    refine ⟨U, hUopen, hxU, δx / 2, by linarith, Real.exp ((B + |r|) * T), Real.exp_pos _,
      fun y hy ε hε0 hε1 t ht => ?_⟩
    have hεV : ε ∈ V := hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε0]; linarith)
    have hmem_p : ‖exp (T • hfg (y, ε))‖ < Real.exp (r * T) ∧ ‖hfg (y, ε)‖ < B :=
      hWsub (show (y, ε) ∈ W ∩ (S ×ˢ Set.univ) from ⟨hUVsub ⟨hy.1, hεV⟩, ⟨hy.2, trivial⟩⟩)
    have hy1 : ‖exp (T • hfg (y, ε))‖ < Real.exp (r * T) := hmem_p.1
    have hy2 : ‖hfg (y, ε)‖ < B := hmem_p.2
    let k : ℕ := ⌊t / T⌋₊
    let s : ℝ := t - (k : ℝ) * T
    have hs0 : 0 ≤ s := by
      have := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg ht hTpos.le)) hTpos.le
      rw [div_mul_cancel₀ _ hTpos.ne'] at this; linarith
    have hsT : s ≤ T := by
      have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (t / T)) hTpos
      rw [div_mul_cancel₀ _ hTpos.ne'] at this; linarith
    rw [show t = s + (k : ℝ) * T by ring, mat_exp_add_smul, mat_exp_nat_mul]
    calc ‖exp (s • hfg (y, ε)) * exp (T • hfg (y, ε)) ^ k‖
        ≤ ‖exp (s • hfg (y, ε))‖ * ‖exp (T • hfg (y, ε)) ^ k‖ := norm_mul_le _ _
      _ ≤ Real.exp (B * s) * (‖exp (T • hfg (y, ε))‖ ^ k) :=
          mul_le_mul (SwitchedDAE.norm_time_exp_le _ hs0 hy2.le) (norm_pow_le _ k)
            (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (B * T) * ((Real.exp (r * T)) ^ k) := by
          gcongr
      _ = Real.exp (B * T + r * ((k : ℝ) * T)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((B + |r|) * T) * Real.exp (r * (s + (k : ℝ) * T)) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have h1 : -|r| * s ≤ r * s := by nlinarith [neg_abs_le r]
          have h2 : -|r| * T ≤ -|r| * s := by nlinarith [abs_nonneg r]
          nlinarith
  choose U hUopen hxU δx hδx Cx hCx hCx_bd using fun x : S => hloc x.val x.property
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover (fun x : S => U x) (fun x => hUopen x)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  by_cases hFne : F.Nonempty
  · refine ⟨1 + ∑ x ∈ F, Cx x, F.inf' hFne δx,
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun x _ => (hCx x).le),
      (Finset.lt_inf'_iff hFne).mpr (fun x _ => hδx x),
      fun y hy ε hε0 hε1 t ht => ?_⟩
    obtain ⟨x, hxF, hyU⟩ := Set.mem_iUnion₂.mp (hF hy)
    calc ‖exp (t • (f y + ε • g y))‖
        ≤ Cx x * Real.exp (r * t) := hCx_bd x y ⟨hyU, hy⟩ ε hε0 (hε1.trans (Finset.inf'_le _ hxF)) t ht
      _ ≤ (1 + ∑ x' ∈ F, Cx x') * Real.exp (r * t) := by
          gcongr
          have : Cx x ≤ ∑ x' ∈ F, Cx x' :=
            Finset.single_le_sum (fun x' _ => (hCx x').le) hxF
          linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hFne
    subst hFne
    exact ⟨1, 1, zero_lt_one, zero_lt_one, fun y hy => by simpa using hF hy⟩

end ImpulsiveProof

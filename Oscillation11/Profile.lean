module
public import Oscillation11.ProofStatement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Oscillatory profile function `P(φ)` (Theorem 1.1, §3.3)

Proves:
- `profile_isGreatest`: every phase `φ` attains `profile φ = sSup (profileValues φ)` on `[0, ∞)`.
- `profile_periodic` & `profile_add_int_mul_pi`: `π`-periodicity.
- `profile_lipschitz`: `1`-Lipschitzness (hence continuity).
- `profile_le_quarter` & `profile_attains_quarter`: exact maximum `1/4` at `π - log 2 / 8`.
- `profile_pi_div_two_lt_eighth`: `profile (π / 2) ≤ 1 / (8 e) < 1 / 8`.
- `profile_exists_min`: existence of `m = min P < 1 / 8` and `Set.range profile = Set.Icc m (1/4)`.
- `clusters_eq_of_profileEstimate`: deduces `clusters K = Set.Icc (m - 1/8) (1/8)` from
  `ProfileEstimate K`.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal

namespace ImpulsiveProof

/-- Objective function `f_φ(u) = e^{-u} |cos(φ + u/8)| - e^{-2u}` in (1.6). -/
def f_prof (φ u : ℝ) : ℝ :=
  Real.exp (-u) * |Real.cos (φ + u / 8)| - Real.exp (-2 * u)

lemma f_prof_continuous (φ : ℝ) : Continuous (f_prof φ) := by
  unfold f_prof; continuity

lemma f_prof_le_exp (φ u : ℝ) : f_prof φ u ≤ Real.exp (-u) := by
  unfold f_prof
  have h1 : |Real.cos (φ + u / 8)| ≤ 1 := Real.abs_cos_le_one _
  have h2 : 0 ≤ Real.exp (-2 * u) := (Real.exp_pos _).le
  have h3 : Real.exp (-u) * |Real.cos (φ + u / 8)| ≤ Real.exp (-u) * 1 :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  linarith

lemma exists_f_prof_pos (φ : ℝ) : ∃ u : ℝ, 0 ≤ u ∧ 0 < f_prof φ u := by
  obtain ⟨k, hk⟩ := exists_int_gt ((φ + 1 / 8) / Real.pi)
  let u : ℝ := 8 * ((k : ℝ) * Real.pi - φ)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu_pos : 1 < u := by
    have : φ + 1 / 8 < (k : ℝ) * Real.pi := (div_lt_iff₀ hpi).mp hk
    simp only [u]; linarith
  refine ⟨u, by linarith, ?_⟩
  unfold f_prof
  have harg : φ + u / 8 = (k : ℝ) * Real.pi := by simp only [u]; ring
  rw [harg, Real.cos_int_mul_pi, abs_zpow, abs_neg, abs_one, one_zpow, mul_one]
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

lemma profile_isGreatest (φ : ℝ) : IsGreatest (profileValues φ) (profile φ) := by
  obtain ⟨u₀, hu₀, hpos₀⟩ := exists_f_prof_pos φ
  let U : ℝ := max u₀ (Real.log (2 / f_prof φ u₀))
  have hU_nn : 0 ≤ U := hu₀.trans (le_max_left _ _)
  have hU_tail : ∀ u : ℝ, U < u → f_prof φ u ≤ f_prof φ u₀ := by
    intro u hu
    have hlog : Real.log (2 / f_prof φ u₀) < u := lt_of_le_of_lt (le_max_right _ _) hu
    have he := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log (by positivity)] at he
    have hinv : Real.exp (-u) < f_prof φ u₀ / 2 := by
      rw [Real.exp_neg, show f_prof φ u₀ / 2 = (2 / f_prof φ u₀)⁻¹ by field_simp]
      exact inv_strictAnti₀ (by positivity) he
    linarith [f_prof_le_exp φ u]
  have hne : (Set.Icc (0 : ℝ) U).Nonempty := ⟨0, le_rfl, hU_nn⟩
  obtain ⟨u_max, hu_mem, hu_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne (f_prof_continuous φ).continuousOn
  have hgr : IsGreatest (profileValues φ) (f_prof φ u_max) := by
    refine ⟨⟨u_max, hu_mem.1, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    by_cases hle : u ≤ U
    · exact hu_max ⟨hu, hle⟩
    · push Not at hle
      exact (hU_tail u hle).trans (hu_max ⟨hu₀, le_max_left _ _⟩)
  have heq : profile φ = f_prof φ u_max := hgr.csSup_eq
  rwa [heq]

lemma profile_pos (φ : ℝ) : 0 < profile φ := by
  obtain ⟨u₀, hu₀, hpos₀⟩ := exists_f_prof_pos φ
  exact lt_of_lt_of_le hpos₀ ((profile_isGreatest φ).2 ⟨u₀, hu₀, rfl⟩)

lemma profile_periodic (φ : ℝ) : profile (φ + Real.pi) = profile φ := by
  have heq : profileValues (φ + Real.pi) = profileValues φ := by
    unfold profileValues
    congr 1; ext u
    rw [show φ + Real.pi + u / 8 = (φ + u / 8) + Real.pi by ring, Real.cos_add_pi, abs_neg]
  simp [profile, heq]

lemma profile_add_int_mul_pi (φ : ℝ) (n : ℤ) : profile (φ + (n : ℝ) * Real.pi) = profile φ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have : φ + ((k + 1 : ℤ) : ℝ) * Real.pi = (φ + (k : ℝ) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [this, profile_periodic]
    simpa using ih
  | pred k ih =>
    have h1 := profile_periodic (φ + (-(k : ℤ) - 1 : ℤ) * Real.pi)
    have h2 : φ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Real.pi + Real.pi = φ + ((-(k : ℤ) : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [h2] at h1
    exact h1.symm.trans ih

lemma f_prof_sub_le (φ₁ φ₂ u : ℝ) (hu : 0 ≤ u) :
    f_prof φ₁ u - f_prof φ₂ u ≤ |φ₁ - φ₂| := by
  unfold f_prof
  have h1 : |Real.cos (φ₁ + u / 8)| - |Real.cos (φ₂ + u / 8)| ≤
      |Real.cos (φ₁ + u / 8) - Real.cos (φ₂ + u / 8)| := abs_sub_abs_le_abs_sub _ _
  have h2 : |Real.cos (φ₁ + u / 8) - Real.cos (φ₂ + u / 8)| ≤ |φ₁ - φ₂| := by
    have := Real.abs_cos_sub_cos_le (φ₁ + u / 8) (φ₂ + u / 8)
    simpa [add_sub_add_right_eq_sub] using this
  have h3 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc Real.exp (-u) * |Real.cos (φ₁ + u / 8)| - Real.exp (-2 * u) -
        (Real.exp (-u) * |Real.cos (φ₂ + u / 8)| - Real.exp (-2 * u))
      = Real.exp (-u) * (|Real.cos (φ₁ + u / 8)| - |Real.cos (φ₂ + u / 8)|) := by ring
    _ ≤ Real.exp (-u) * |φ₁ - φ₂| := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le
    _ ≤ 1 * |φ₁ - φ₂| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    _ = |φ₁ - φ₂| := one_mul _

lemma profile_lipschitz : LipschitzWith 1 profile := by
  refine LipschitzWith.of_dist_le_mul fun φ₁ φ₂ => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  have h1 : profile φ₁ - profile φ₂ ≤ |φ₁ - φ₂| := by
    obtain ⟨u, hu, heq⟩ := (profile_isGreatest φ₁).1
    have hle : f_prof φ₂ u ≤ profile φ₂ := (profile_isGreatest φ₂).2 ⟨u, hu, rfl⟩
    have hsub := f_prof_sub_le φ₁ φ₂ u hu
    change f_prof φ₁ u = profile φ₁ at heq
    linarith
  have h2 : profile φ₂ - profile φ₁ ≤ |φ₁ - φ₂| := by
    obtain ⟨u, hu, heq⟩ := (profile_isGreatest φ₂).1
    have hle : f_prof φ₁ u ≤ profile φ₁ := (profile_isGreatest φ₁).2 ⟨u, hu, rfl⟩
    have hsub := f_prof_sub_le φ₂ φ₁ u hu
    rw [abs_sub_comm] at hsub
    change f_prof φ₂ u = profile φ₂ at heq
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma profile_continuous : Continuous profile := profile_lipschitz.continuous

lemma profile_le_quarter (φ : ℝ) : profile φ ≤ 1 / 4 := by
  obtain ⟨u, _, heq⟩ := (profile_isGreatest φ).1
  change f_prof φ u = profile φ at heq
  rw [← heq]
  have h1 : Real.exp (-u) * |Real.cos (φ + u / 8)| ≤ Real.exp (-u) :=
    mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have h2 : Real.exp (-2 * u) = (Real.exp (-u)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  unfold f_prof; rw [h2]
  nlinarith [sq_nonneg (Real.exp (-u) - 1 / 2)]

lemma profile_attains_quarter : profile (Real.pi - Real.log 2 / 8) = 1 / 4 := by
  refine le_antisymm (profile_le_quarter _) ?_
  have hmem : f_prof (Real.pi - Real.log 2 / 8) (Real.log 2) ∈
      profileValues (Real.pi - Real.log 2 / 8) :=
    ⟨Real.log 2, Real.log_nonneg (by norm_num), rfl⟩
  have hval : f_prof (Real.pi - Real.log 2 / 8) (Real.log 2) = 1 / 4 := by
    unfold f_prof
    have harg : Real.pi - Real.log 2 / 8 + Real.log 2 / 8 = Real.pi := by ring
    rw [harg, Real.cos_pi, abs_neg, abs_one, mul_one,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      show -2 * Real.log 2 = (-Real.log 2) * 2 by ring, Real.exp_mul,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [← hval]
  exact (profile_isGreatest _).2 hmem

lemma profile_pi_div_two_lt_eighth : profile (Real.pi / 2) < 1 / 8 := by
  obtain ⟨u, hu, heq⟩ := (profile_isGreatest (Real.pi / 2)).1
  change f_prof (Real.pi / 2) u = profile (Real.pi / 2) at heq
  rw [← heq]
  have h1 : |Real.cos (Real.pi / 2 + u / 8)| ≤ u / 8 := by
    have hu0 : 0 ≤ u := hu
    rw [add_comm, Real.cos_add_pi_div_two, abs_neg]
    calc |Real.sin (u / 8)| ≤ |u / 8| := Real.abs_sin_le_abs
      _ = u / 8 := abs_of_nonneg (by linarith)
  have h2 : u * Real.exp (-u) ≤ Real.exp (-1) := by
    have : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
    calc u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
  have he_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hinv_lt : Real.exp (-1) < 1 := by
    rw [Real.exp_neg]; exact inv_lt_one_of_one_lt₀ he_gt
  unfold f_prof
  have h3 : Real.exp (-u) * |Real.cos (Real.pi / 2 + u / 8)| ≤ (1 / 8) * (u * Real.exp (-u)) := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-u)).le
    linarith
  have h4 : 0 < Real.exp (-2 * u) := Real.exp_pos _
  linarith

lemma profile_range_eq_Icc_pi : Set.range profile = profile '' Set.Icc 0 Real.pi := by
  ext y; constructor
  · rintro ⟨φ, rfl⟩
    let k : ℤ := ⌊φ / Real.pi⌋
    refine ⟨φ - (k : ℝ) * Real.pi, ?_, ?_⟩
    · have h1 : (k : ℝ) ≤ φ / Real.pi := Int.floor_le _
      have h2 : φ / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hpi : 0 < Real.pi := Real.pi_pos
      have hm1 := mul_le_mul_of_nonneg_right h1 hpi.le
      have hm2 := mul_lt_mul_of_pos_right h2 hpi
      rw [div_mul_cancel₀ _ hpi.ne'] at hm1 hm2
      exact ⟨by linarith, by linarith⟩
    · have := profile_add_int_mul_pi (φ - (k : ℝ) * Real.pi) k
      simpa [sub_add_cancel] using this.symm
  · rintro ⟨φ, _, rfl⟩; exact ⟨φ, rfl⟩

lemma profile_exists_min :
    ∃ m : ℝ, IsLeast (Set.range profile) m ∧ m < 1 / 8 ∧ Set.range profile = Set.Icc m (1 / 4) := by
  have hne : (Set.Icc (0 : ℝ) Real.pi).Nonempty := ⟨0, le_rfl, Real.pi_pos.le⟩
  obtain ⟨φm, hφm_mem, hφm_min⟩ :=
    isCompact_Icc.exists_isMinOn hne profile_continuous.continuousOn
  let m := profile φm
  have hm_least : IsLeast (Set.range profile) m := by
    rw [profile_range_eq_Icc_pi]
    exact ⟨⟨φm, hφm_mem, rfl⟩, fun y ⟨φ, hφ, hy⟩ => hy ▸ hφm_min hφ⟩
  have hm_lt : m < 1 / 8 :=
    lt_of_le_of_lt (hm_least.2 ⟨Real.pi / 2, rfl⟩) profile_pi_div_two_lt_eighth
  have hmax : IsGreatest (Set.range profile) (1 / 4) :=
    ⟨⟨Real.pi - Real.log 2 / 8, profile_attains_quarter⟩, fun _ ⟨φ, hφ⟩ => hφ ▸ profile_le_quarter φ⟩
  refine ⟨m, hm_least, hm_lt, Set.Subset.antisymm ?_ ?_⟩
  · exact fun y hy => ⟨hm_least.2 hy, hmax.2 hy⟩
  · have hconn : IsConnected (Set.range profile) := by
      rw [profile_range_eq_Icc_pi]
      exact (isConnected_Icc Real.pi_pos.le).image profile profile_continuous.continuousOn
    exact hconn.isPreconnected.Icc_subset hm_least.1 hmax.1

lemma clusters_eq_of_profileEstimate {K : Set (Mode 56)} (hpe : ProfileEstimate K)
    {m : ℝ} (hm : IsLeast (Set.range profile) m) (hspan : Set.range profile = Set.Icc m (1 / 4)) :
    clusters K = Set.Icc ((m - 1 / 8 : ℝ) : EReal) ((1 / 8 : ℝ) : EReal) := by
  obtain ⟨c, δ, hc, hδ, hδ1, hbd⟩ := hpe
  ext v; constructor
  · -- `⊆`: every cluster point lies in `[m - 1/8, 1/8]`
    intro hv
    have herr_lim : Tendsto (fun ε : ℝ => c * ε * Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
      have heq : (fun ε : ℝ => c * ε * Real.log (1 / ε)) = fun ε => (-c) * (ε * Real.log ε) := by
        funext ε; rw [one_div, Real.log_inv]; ring
      rw [heq]; simpa using h1.const_mul (-c)
    have hlo : ((m - 1 / 8 : ℝ) : EReal) ≤ v := by
      by_contra hlt; push Not at hlt
      obtain ⟨r, hrv, hrm⟩ := EReal.exists_between_coe_real hlt
      have hr_lt : r < m - 1 / 8 := EReal.coe_lt_coe_iff.mp hrm
      have hev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, exponent K ε ∈ Set.Ioi (r : EReal) := by
        filter_upwards [Ioo_mem_nhdsGT hδ,
          herr_lim.eventually (gt_mem_nhds (sub_pos.mpr hr_lt))] with ε hε hsm
        obtain ⟨l, hl_eq, hl_bd⟩ := hbd ε hε.1 hε.2
        have hpm : m ≤ profile (Real.log (1 / ε) / 16) := hm.2 ⟨_, rfl⟩
        rw [hl_eq]; exact EReal.coe_lt_coe_iff.mpr (by linarith [(abs_le.mp hl_bd).1])
      have hbad := (hv.frequently (Iio_mem_nhds hrv)).and_eventually hev1
      obtain ⟨ε, h1, h2⟩ := hbad.exists
      exact not_lt_of_ge (le_of_lt h1) h2
    have hhi : v ≤ ((1 / 8 : ℝ) : EReal) := by
      by_contra hgt; push Not at hgt
      obtain ⟨r, hr1, hrv⟩ := EReal.exists_between_coe_real hgt
      have hr_gt : 1 / 8 < r := EReal.coe_lt_coe_iff.mp hr1
      have hev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, exponent K ε ∈ Set.Iio (r : EReal) := by
        filter_upwards [Ioo_mem_nhdsGT hδ,
          herr_lim.eventually (gt_mem_nhds (sub_pos.mpr hr_gt))] with ε hε hsm
        obtain ⟨l, hl_eq, hl_bd⟩ := hbd ε hε.1 hε.2
        have hpm : profile (Real.log (1 / ε) / 16) ≤ 1 / 4 := profile_le_quarter _
        rw [hl_eq]; exact EReal.coe_lt_coe_iff.mpr (by linarith [(abs_le.mp hl_bd).2])
      have hbad := (hv.frequently (Ioi_mem_nhds hrv)).and_eventually hev1
      obtain ⟨ε, h1, h2⟩ := hbad.exists
      exact not_lt_of_ge (le_of_lt h1) h2
    exact ⟨hlo, hhi⟩
  · -- `⊇`: realize every `x ∈ [m - 1/8, 1/8]` via `ε_n = exp (-16 * (φ + n * π))`
    rintro ⟨hlo, hhi⟩
    have hv_ne_bot : v ≠ ⊥ := fun h => by
      rw [h] at hlo; exact not_le_of_gt (EReal.bot_lt_coe _) hlo
    have hv_ne_top : v ≠ ⊤ := fun h => by
      rw [h] at hhi; exact not_le_of_gt (EReal.coe_lt_top _) hhi
    let x : ℝ := v.toReal
    have hv_eq : v = (x : EReal) := (EReal.coe_toReal hv_ne_top hv_ne_bot).symm
    rw [hv_eq] at hlo hhi ⊢
    have hx_mem : x + 1 / 8 ∈ Set.Icc m (1 / 4) := by
      exact ⟨by linarith [EReal.coe_le_coe_iff.mp hlo], by linarith [EReal.coe_le_coe_iff.mp hhi]⟩
    rw [← hspan] at hx_mem
    obtain ⟨φ, hφ⟩ := hx_mem
    let ε_seq : ℕ → ℝ := fun n => Real.exp (-16 * (φ + (n : ℝ) * Real.pi))
    have hε_pos : ∀ n, 0 < ε_seq n := fun n => Real.exp_pos _
    have hε_lim0 : Tendsto ε_seq atTop (𝓝 0) := by
      have hlin : Tendsto (fun n : ℕ => φ + (n : ℝ) * Real.pi) atTop atTop :=
        tendsto_atTop_add_const_left atTop φ
          (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos)
      have hneg : Tendsto (fun n : ℕ => -16 * (φ + (n : ℝ) * Real.pi)) atTop atBot := by
        have h16 := hlin.const_mul_atTop (show (0 : ℝ) < 16 by norm_num)
        refine (tendsto_neg_atTop_atBot.comp h16).congr fun n => ?_
        change -(16 * (φ + (n : ℝ) * Real.pi)) = -16 * (φ + (n : ℝ) * Real.pi)
        ring
      exact Real.tendsto_exp_atBot.comp hneg
    have hε_nhds : Tendsto ε_seq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim0
        (Eventually.of_forall hε_pos)
    have hlog_eq : ∀ n, Real.log (1 / ε_seq n) / 16 = φ + (n : ℝ) * Real.pi := fun n => by
      simp only [ε_seq, one_div, ← Real.exp_neg, Real.log_exp]; ring
    have hexp_lim : Tendsto (fun n => exponent K (ε_seq n)) atTop (𝓝 (x : EReal)) := by
      have hreal : ∀ᶠ n in atTop, ∃ l : ℝ, exponent K (ε_seq n) = (l : EReal) ∧
          |l - x| ≤ c * ε_seq n * Real.log (1 / ε_seq n) := by
        filter_upwards [hε_lim0.eventually (gt_mem_nhds hδ)] with n hn
        obtain ⟨l, hl_eq, hl_bd⟩ := hbd (ε_seq n) (hε_pos n) hn
        have hp_eq : profile (φ + (n : ℝ) * Real.pi) = profile φ := by
          simpa using profile_add_int_mul_pi φ (n : ℤ)
        rw [hlog_eq n, hp_eq, hφ] at hl_bd
        refine ⟨l, hl_eq, ?_⟩
        convert hl_bd using 2; ring
      have herr_seq : Tendsto (fun n => c * ε_seq n * Real.log (1 / ε_seq n)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => ε_seq n * Real.log (ε_seq n)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
            simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
          exact h0.comp hε_nhds
        have heq : (fun n => c * ε_seq n * Real.log (1 / ε_seq n)) =
            fun n => (-c) * (ε_seq n * Real.log (ε_seq n)) := by
          funext n; rw [one_div, Real.log_inv]; ring
        rw [heq]; simpa using h1.const_mul (-c)
      rw [tendsto_order]; constructor
      · intro a ha
        cases a with
        | bot =>
          filter_upwards [hreal] with n ⟨l, hl, _⟩; rw [hl]; exact EReal.bot_lt_coe l
        | top => exact absurd ha (by simp)
        | coe r =>
          have hrx : r < x := EReal.coe_lt_coe_iff.mp ha
          filter_upwards [hreal, herr_seq.eventually (gt_mem_nhds (sub_pos.mpr hrx))] with n
            ⟨l, hl, hbd'⟩ hsm
          rw [hl]; exact EReal.coe_lt_coe_iff.mpr (by linarith [(abs_le.mp hbd').1])
      · intro a ha
        cases a with
        | bot => exact absurd ha (by simp)
        | top =>
          filter_upwards [hreal] with n ⟨l, hl, _⟩; rw [hl]; exact EReal.coe_lt_top l
        | coe r =>
          have hxr : x < r := EReal.coe_lt_coe_iff.mp ha
          filter_upwards [hreal, herr_seq.eventually (gt_mem_nhds (sub_pos.mpr hxr))] with n
            ⟨l, hl, hbd'⟩ hsm
          rw [hl]; exact EReal.coe_lt_coe_iff.mpr (by linarith [(abs_le.mp hbd').2])
    exact MapClusterPt.of_comp hε_nhds hexp_lim.mapClusterPt

end ImpulsiveProof

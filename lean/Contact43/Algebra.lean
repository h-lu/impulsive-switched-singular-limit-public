module
public import Contact43.ProofStatement
public import Impulsive.SingleDwell
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Algebra membership, canonical induced operators, and quotient norms (Theorem 4.3)

Establishes that completed fast transfers, their first variations, slow transfers `L i t`,
Duhamel integrands, and window-split dwells all belong to `transferAlgebra K`. Defines the
canonical continuous algebra homomorphism `inducedMap : transferAlgebra K →L[ℝ] V.Op`
for any invariant factor `V`, proves `‖T‖ ≤ ‖X‖` and `gelfandRadius T ≤ gelfandRadius (toCLM X)`,
and provides `IsNormOn` / `UnitDual` equivalence and Hahn-Banach supporting functionals.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace MeasureTheory intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace ImpulsiveProof

/-! ### Membership in `transferAlgebra K` -/

section AlgebraMem
variable {d : ℕ} {K : Set (Mode d)}

lemma transferAlgebra_isClosed : IsClosed (transferAlgebra K : Set (Mat d)) :=
  (transferAlgebra K).toSubmodule.isClosed_of_finiteDimensional

lemma reset_mul_list_mem {i : Mode d} (hi : i ∈ K) (zs : List (Mat d))
    (hzs : ∀ Z ∈ zs, Z = F i ∨ Z = G i) :
    R i * zs.prod ∈ transferAlgebra K :=
  Algebra.subset_adjoin ⟨i, hi, zs, hzs, rfl⟩

lemma reset_mem_transferAlgebra {i : Mode d} (hi : i ∈ K) :
    R i ∈ transferAlgebra K := by
  simpa using reset_mul_list_mem hi [] (by simp)

lemma reset_mul_pow_mem {i : Mode d} (hi : i ∈ K) {Z : Mat d}
    (hZ : Z ∈ Subalgebra.toSubmodule (Algebra.adjoin ℝ ({F i, G i} : Set (Mat d)))) :
    R i * Z ∈ transferAlgebra K := by
  let prods : Set (Mat d) := {X | ∃ zs : List (Mat d), (∀ A ∈ zs, A = F i ∨ A = G i) ∧ X = zs.prod}
  have hsub : Algebra.adjoin ℝ ({F i, G i} : Set (Mat d)) ≤
      { carrier := (Submodule.span ℝ prods : Set (Mat d))
        add_mem' := Submodule.add_mem _
        zero_mem' := Submodule.zero_mem _
        one_mem' := Submodule.subset_span ⟨[], by simp, by simp⟩
        mul_mem' := by
          intro x y hx hy
          induction hx using Submodule.span_induction with
          | mem a ha =>
            obtain ⟨la, hla, rfl⟩ := ha
            induction hy using Submodule.span_induction with
            | mem b hb =>
              obtain ⟨lb, hlb, rfl⟩ := hb
              exact Submodule.subset_span ⟨la ++ lb,
                fun A hA => (List.mem_append.mp hA).elim (hla A) (hlb A), by simp⟩
            | zero => simp
            | add b₁ b₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
            | smul c b _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
          | zero => simp
          | add a₁ a₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
          | smul c a _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
        algebraMap_mem' := fun r => by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], by simp, by simp⟩) } := by
    refine Algebra.adjoin_le fun A hA => ?_
    refine Submodule.subset_span ⟨[A], ?_, by simp⟩
    intro B hB
    rw [List.mem_singleton.mp hB]
    exact hA
  have hspan : Z ∈ Submodule.span ℝ prods := hsub hZ
  clear hsub hZ
  induction hspan using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨zs, hzs, rfl⟩ := hX
    exact reset_mul_list_mem hi zs hzs
  | zero => simp
  | add X₁ X₂ _ _ ih₁ ih₂ => rw [mul_add]; exact (transferAlgebra K).add_mem ih₁ ih₂
  | smul c X _ ih => rw [mul_smul_comm]; exact (transferAlgebra K).smul_mem ih c

lemma reset_mul_exp_mem {i : Mode d} (hi : i ∈ K) {H : Mat d}
    (hH : H ∈ Algebra.adjoin ℝ ({F i, G i} : Set (Mat d))) (s : ℝ) :
    R i * exp (s • H) ∈ transferAlgebra K := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
  let ℬi := Algebra.adjoin ℝ ({F i, G i} : Set (Mat d))
  have hpow : ∀ k : ℕ, (s • H) ^ k ∈ ℬi := fun k =>
    ℬi.pow_mem (ℬi.smul_mem hH s) k
  let partialSum : ℕ → Mat d := fun N =>
    ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • (s • H) ^ k
  have hmem_ps : ∀ N : ℕ, R i * partialSum N ∈ transferAlgebra K := fun N =>
    reset_mul_pow_mem hi (ℬi.sum_mem fun k _ => ℬi.smul_mem (hpow k) _)
  have hlim_ps : Tendsto partialSum atTop (𝓝 (exp (s • H))) :=
    (exp_series_hasSum_exp' (𝕂 := ℝ) (s • H)).tendsto_sum_nat
  have hlim : Tendsto (fun N => R i * partialSum N) atTop (𝓝 (R i * exp (s • H))) :=
    (tendsto_const_nhds.mul hlim_ps)
  exact transferAlgebra_isClosed.mem_of_tendsto hlim (Eventually.of_forall hmem_ps)

lemma reset_mul_prod_exp_mem {i : Mode d} (hi : i ∈ K)
    {Hs : List (Mat d)} (hHs : ∀ H ∈ Hs, H ∈ Algebra.adjoin ℝ ({F i, G i} : Set (Mat d))) :
    R i * (Hs.map exp).prod ∈ transferAlgebra K := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
  let ℬi := Algebra.adjoin ℝ ({F i, G i} : Set (Mat d))
  have hℬi_closed : IsClosed (ℬi : Set (Mat d)) := ℬi.toSubmodule.isClosed_of_finiteDimensional
  have hexp_mem : ∀ H ∈ ℬi, exp H ∈ ℬi := fun H hH => by
    have hlim : Tendsto (fun N => ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • H ^ k)
        atTop (𝓝 (exp H)) := (exp_series_hasSum_exp' (𝕂 := ℝ) H).tendsto_sum_nat
    exact hℬi_closed.mem_of_tendsto hlim (Eventually.of_forall fun N =>
      ℬi.sum_mem fun k _ => ℬi.smul_mem (ℬi.pow_mem hH k) _)
  have hprod_mem : (Hs.map exp).prod ∈ ℬi := by
    induction Hs with
    | nil => exact ℬi.one_mem
    | cons H rest ih =>
      simp only [List.map_cons, List.prod_cons]
      exact ℬi.mul_mem (hexp_mem H (hHs H List.mem_cons_self))
        (ih fun H' hH' => hHs H' (List.mem_cons_of_mem _ hH'))
  exact reset_mul_pow_mem hi hprod_mem

lemma F_mem_adjoin {i : Mode d} : F i ∈ Algebra.adjoin ℝ ({F i, G i} : Set (Mat d)) :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

lemma G_mem_adjoin {i : Mode d} : G i ∈ Algebra.adjoin ℝ ({F i, G i} : Set (Mat d)) :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))

lemma F_add_smul_G_mem_adjoin {i : Mode d} (z : ℝ) :
    F i + z • G i ∈ Algebra.adjoin ℝ ({F i, G i} : Set (Mat d)) :=
  (Algebra.adjoin ℝ ({F i, G i} : Set (Mat d))).add_mem F_mem_adjoin
    ((Algebra.adjoin ℝ ({F i, G i} : Set (Mat d))).smul_mem G_mem_adjoin z)

lemma U_mem_transferAlgebra {i : Mode d} (hi : i ∈ K) (s : ℝ) :
    U i s ∈ transferAlgebra K :=
  reset_mul_exp_mem hi F_mem_adjoin s

lemma physical_mem_adjoin {i : Mode d} (ε : ℝ) :
    physical ε i ∈ Algebra.adjoin ℝ ({F i, G i} : Set (Mat d)) :=
  (Algebra.adjoin ℝ ({F i, G i} : Set (Mat d))).add_mem
    ((Algebra.adjoin ℝ ({F i, G i} : Set (Mat d))).smul_mem F_mem_adjoin ε⁻¹)
    G_mem_adjoin

lemma reset_mul_exp_phys_mem {i : Mode d} (hi : i ∈ K) (ε t : ℝ) :
    R i * exp (t • physical ε i) ∈ transferAlgebra K :=
  reset_mul_exp_mem hi (physical_mem_adjoin ε) t

lemma Yword_mem_transferAlgebra (w : Word K) (z : ℝ) :
    Yword w z ∈ transferAlgebra K := by
  induction w with
  | nil => simp [Yword]
  | cons a w ih =>
    have heq : Yword (a :: w) z = Yword w z * (R a.1.val * exp (a.2.val • (F a.1.val + z • G a.1.val))) :=
      product_cons (fun i => F i + z • G i) a w
    rw [heq]
    exact (transferAlgebra K).mul_mem ih (reset_mul_exp_mem a.1.property (F_add_smul_G_mem_adjoin z) a.2.val)

lemma norm_exp_smul_le {n : ℕ} [NeZero n] (A : Mat n) (t : ℝ) :
    ‖exp (t • A)‖ ≤ Real.exp (|t| * ‖A‖) := by
  have h1 : ∀ (B : Mat n) (s : ℝ), 0 ≤ s → ‖exp (s • B)‖ ≤ Real.exp (s * ‖B‖) := fun B s hs => by
    have h := norm_exp_add_le_of_exp_bound (A := (0 : Mat n)) (B := B) (C := 1) zero_le_one
      (fun u _ => by simp [NormedSpace.exp_zero]) hs
    simpa [zero_add, one_mul, mul_comm] using h
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact h1 A t ht
  · rw [abs_of_nonpos ht, show t • A = (-t) • (-A) by simp]
    simpa [norm_neg] using h1 (-A) (-t) (neg_nonneg.mpr ht)

lemma hasDerivAt_exp_line {n : ℕ} [NeZero n] (A B : Mat n) (s z₀ : ℝ) :
    HasDerivAt (fun z : ℝ => exp (s • (A + z • B)))
      (∫ u in (0 : ℝ)..s, exp ((s - u) • (A + z₀ • B)) * B * exp (u • (A + z₀ • B))) z₀ := by
  let M₀ : Mat n := A + z₀ • B
  let L : Mat n := ∫ u in (0 : ℝ)..s, exp ((s - u) • M₀) * B * exp (u • M₀)
  have hL_cont : Continuous (fun u : ℝ => exp ((s - u) • M₀) * B * exp (u • M₀)) :=
    (((continuous_mat_exp_smul M₀).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (continuous_mat_exp_smul M₀)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhds]
  intro η hη
  let C0 : ℝ := Real.exp (|s| * ‖M₀‖)
  let C1 : ℝ := Real.exp (|s| * (‖M₀‖ + ‖B‖))
  let K : ℝ := |s| * C0 * ‖B‖ * (|s| * C1 * ‖B‖) + 1
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := min 1 (η / K)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hη hK_pos)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos), self_mem_nhdsWithin] with h hh hne
  have hh_abs : |h| < δ := by simpa [Real.dist_eq] using hh
  have hh1 : |h| ≤ 1 := hh_abs.le.trans (min_le_left _ _)
  have hduh : exp (s • (A + (z₀ + h) • B)) - exp (s • M₀) =
      h • ∫ u in (0 : ℝ)..s, exp ((s - u) • M₀) * B * exp (u • (M₀ + h • B)) := by
    have heq : A + (z₀ + h) • B = M₀ + h • B := by simp only [M₀, add_smul]; abel
    rw [heq, duhamel_left M₀ (h • B) s]
    have hpull : (fun u : ℝ => exp ((s - u) • M₀) * (h • B) * exp (u • (M₀ + h • B))) =
        fun u : ℝ => h • (exp ((s - u) • M₀) * B * exp (u • (M₀ + h • B))) := by
      ext u; simp [smul_mul_assoc]
    rw [hpull, intervalIntegral.integral_smul]
  have hLh_cont : Continuous (fun u : ℝ => exp ((s - u) • M₀) * B * exp (u • (M₀ + h • B))) :=
    (((continuous_mat_exp_smul M₀).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (continuous_mat_exp_smul (M₀ + h • B))
  rw [dist_eq_norm, show h⁻¹ • (exp (s • (A + (z₀ + h) • B)) - exp (s • M₀)) - L =
      ∫ u in (0 : ℝ)..s, exp ((s - u) • M₀) * B *
        (exp (u • (M₀ + h • B)) - exp (u • M₀)) by
    rw [hduh, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [show L = ∫ u in (0 : ℝ)..s, exp ((s - u) • M₀) * B * exp (u • M₀) from rfl,
      ← intervalIntegral.integral_sub (hLh_cont.intervalIntegrable 0 s) (hL_cont.intervalIntegrable 0 s)]
    refine intervalIntegral.integral_congr fun u _ => by simp [mul_sub]]
  have hexp_diff : ∀ u ∈ Set.uIcc (0 : ℝ) s,
      ‖exp (u • (M₀ + h • B)) - exp (u • M₀)‖ ≤ |h| * (|s| * C1 * ‖B‖) := by
    intro u hu
    have hu_le : |u| ≤ |s| := by
      rcases le_total 0 s with hs | hs
      · rw [Set.uIcc_of_le hs] at hu
        rw [abs_of_nonneg hu.1, abs_of_nonneg hs]; exact hu.2
      · rw [Set.uIcc_of_ge hs] at hu
        rw [abs_of_nonpos hu.2, abs_of_nonpos hs]; linarith [hu.1]
    rw [duhamel_left M₀ (h • B) u]
    have hpt : ∀ v ∈ Set.uIcc (0 : ℝ) u,
        ‖exp ((u - v) • M₀) * (h • B) * exp (v • (M₀ + h • B))‖ ≤
          |h| * C1 * ‖B‖ := by
      intro v hv
      have huv_sum : |u - v| + |v| = |u| := by
        rcases le_total 0 u with hu0 | hu0
        · rw [Set.uIcc_of_le hu0] at hv
          rw [abs_of_nonneg (sub_nonneg.mpr hv.2), abs_of_nonneg hv.1, abs_of_nonneg hu0]; ring
        · rw [Set.uIcc_of_ge hu0] at hv
          rw [abs_of_nonpos (sub_nonpos.mpr hv.1), abs_of_nonpos hv.2, abs_of_nonpos hu0]; ring
      have hnorm_sum : ‖M₀ + h • B‖ ≤ ‖M₀‖ + ‖B‖ := by
        calc ‖M₀ + h • B‖ ≤ ‖M₀‖ + ‖h • B‖ := norm_add_le _ _
          _ = ‖M₀‖ + |h| * ‖B‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖M₀‖ + 1 * ‖B‖ := by gcongr
          _ = ‖M₀‖ + ‖B‖ := by ring
      calc ‖exp ((u - v) • M₀) * (h • B) * exp (v • (M₀ + h • B))‖
          ≤ ‖exp ((u - v) • M₀)‖ * ‖h • B‖ * ‖exp (v • (M₀ + h • B))‖ :=
            (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ Real.exp (|u - v| * ‖M₀‖) * (|h| * ‖B‖) * Real.exp (|v| * (‖M₀‖ + ‖B‖)) := by
            have h1 := norm_exp_smul_le M₀ (u - v)
            have h2 : ‖exp (v • (M₀ + h • B))‖ ≤ Real.exp (|v| * (‖M₀‖ + ‖B‖)) :=
              (norm_exp_smul_le (M₀ + h • B) v).trans
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnorm_sum (abs_nonneg v)))
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (norm_nonneg _) (by positivity)
        _ ≤ |h| * Real.exp ((|u - v| + |v|) * (‖M₀‖ + ‖B‖)) * ‖B‖ := by
            have hexp_le : Real.exp (|u - v| * ‖M₀‖) * Real.exp (|v| * (‖M₀‖ + ‖B‖)) ≤
                Real.exp ((|u - v| + |v|) * (‖M₀‖ + ‖B‖)) := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (u - v), norm_nonneg B])
            calc Real.exp (|u - v| * ‖M₀‖) * (|h| * ‖B‖) * Real.exp (|v| * (‖M₀‖ + ‖B‖))
                = |h| * (Real.exp (|u - v| * ‖M₀‖) * Real.exp (|v| * (‖M₀‖ + ‖B‖))) * ‖B‖ := by ring
              _ ≤ |h| * Real.exp ((|u - v| + |v|) * (‖M₀‖ + ‖B‖)) * ‖B‖ := by
                  gcongr
        _ ≤ |h| * C1 * ‖B‖ := by
            have : (|u - v| + |v|) * (‖M₀‖ + ‖B‖) ≤ |s| * (‖M₀‖ + ‖B‖) := by
              rw [huv_sum]; exact mul_le_mul_of_nonneg_right hu_le (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr this) (abs_nonneg h)) (norm_nonneg B)
    have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun v : ℝ =>
      exp ((u - v) • M₀) * (h • B) * exp (v • (M₀ + h • B))) (C := |h| * C1 * ‖B‖)
      (fun v hv => hpt v (Set.uIoc_subset_uIcc hv))
    calc ‖∫ v in (0 : ℝ)..u, exp ((u - v) • M₀) * (h • B) * exp (v • (M₀ + h • B))‖
        ≤ (|h| * C1 * ‖B‖) * |u - 0| := hbd_int
      _ = (|h| * C1 * ‖B‖) * |u| := by rw [sub_zero]
      _ ≤ (|h| * C1 * ‖B‖) * |s| := mul_le_mul_of_nonneg_left hu_le (by positivity)
      _ = |h| * (|s| * C1 * ‖B‖) := by ring
  have hbd_outer := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun u : ℝ =>
    exp ((s - u) • M₀) * B * (exp (u • (M₀ + h • B)) - exp (u • M₀)))
    (C := C0 * ‖B‖ * (|h| * (|s| * C1 * ‖B‖)))
    (fun u hu => by
      have hu' : u ∈ Set.uIcc (0 : ℝ) s := Set.uIoc_subset_uIcc hu
      have hsu : |s - u| ≤ |s| := by
        rcases le_total 0 s with hs | hs
        · rw [Set.uIcc_of_le hs] at hu'
          rw [abs_of_nonneg (sub_nonneg.mpr hu'.2), abs_of_nonneg hs]; linarith [hu'.1]
        · rw [Set.uIcc_of_ge hs] at hu'
          rw [abs_of_nonpos (sub_nonpos.mpr hu'.1), abs_of_nonpos hs]; linarith [hu'.2]
      calc ‖exp ((s - u) • M₀) * B * (exp (u • (M₀ + h • B)) - exp (u • M₀))‖
          ≤ ‖exp ((s - u) • M₀)‖ * ‖B‖ * ‖exp (u • (M₀ + h • B)) - exp (u • M₀)‖ :=
            (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ C0 * ‖B‖ * (|h| * (|s| * C1 * ‖B‖)) := by
            have h1 : ‖exp ((s - u) • M₀)‖ ≤ C0 :=
              (norm_exp_smul_le M₀ (s - u)).trans
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsu (norm_nonneg M₀)))
            exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg B)) (hexp_diff u hu')
              (norm_nonneg _) (by positivity))
  calc ‖∫ u in (0 : ℝ)..s, exp ((s - u) • M₀) * B * (exp (u • (M₀ + h • B)) - exp (u • M₀))‖
      ≤ C0 * ‖B‖ * (|h| * (|s| * C1 * ‖B‖)) * |s - 0| := hbd_outer
    _ = |h| * (|s| * C0 * ‖B‖ * (|s| * C1 * ‖B‖)) := by rw [sub_zero]; ring
    _ ≤ |h| * K := mul_le_mul_of_nonneg_left (by simp only [K]; linarith) (abs_nonneg h)
    _ < (η / K) * K := mul_lt_mul_of_pos_right (hh_abs.trans_le (min_le_right _ _)) hK_pos
    _ = η := div_mul_cancel₀ _ hK_pos.ne'

lemma variation_mem_transferAlgebra (w : Word K) :
    variation w ∈ transferAlgebra K := by
  have hdiff : DifferentiableAt ℝ (Yword w) 0 := by
    by_cases hd0 : d = 0
    · subst hd0
      have hc : Yword w = fun _ => 1 := funext fun _ => Subsingleton.elim _ _
      rw [hc]; exact differentiableAt_const (𝕜 := ℝ) (1 : Mat 0)
    · have _ : NeZero d := ⟨hd0⟩
      have : ∀ (w' : Word K) (z₀ : ℝ), DifferentiableAt ℝ (Yword w') z₀ := by
        intro w'
        induction w' with
        | nil =>
          intro z₀
          have hY : Yword ([] : Word K) = fun _ : ℝ => (1 : Mat d) := by ext z; simp [Yword]
          rw [hY]
          exact (hasDerivAt_const z₀ (1 : Mat d)).differentiableAt
        | cons a w'' ih =>
          intro z₀
          have heq : Yword (a :: w'') = fun z => Yword w'' z *
              (R a.1.val * exp (a.2.val • (F a.1.val + z • G a.1.val))) :=
            funext fun z => product_cons (fun i => F i + z • G i) a w''
          rw [heq]
          exact (ih z₀).mul ((differentiableAt_const _).mul
            (hasDerivAt_exp_line (F a.1.val) (G a.1.val) a.2.val z₀).differentiableAt)
      exact this w 0
  have hslope : Tendsto (fun z : ℝ => z⁻¹ • (Yword w z - Yword w 0)) (𝓝[≠] 0) (𝓝 (variation w)) := by
    simpa [variation, slope_def_module] using hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt
  refine transferAlgebra_isClosed.mem_of_tendsto hslope (Eventually.of_forall fun z => ?_)
  exact (transferAlgebra K).smul_mem
    ((transferAlgebra K).sub_mem (Yword_mem_transferAlgebra w z) (Yword_mem_transferAlgebra w 0)) z⁻¹

lemma L_mem_transferAlgebra (hM : Model K) {i : Mode d} (hi : i ∈ K) {t : ℝ} (ht : 0 ≤ t) :
    L i t ∈ transferAlgebra K := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · -- L i 0 = R i * proj i = lim_{s → ∞} U i s
    have hdec := single_dwell_fast_decay hM
    obtain ⟨C, γ, hC, hγ, hbd⟩ := hdec
    have hlim : Tendsto (fun s : ℝ => U i s) atTop (𝓝 (L i 0)) := by
      have heq : L i 0 = R i * proj i := by simp [L, proj, Matrix.mul_assoc]
      rw [heq]
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero' (g := fun s : ℝ => ‖R i‖ * (C * Real.exp (-γ * s)))
        (Eventually.of_forall fun _ => norm_nonneg _)
        ((eventually_ge_atTop (0 : ℝ)).mono fun s hs => ?_) ?_
      · rw [show U i s - R i * proj i = R i * (exp (s • F i) - proj i) by simp [U, mul_sub]]
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (hbd i hi s hs) (norm_nonneg _))
      · exact by
          have : Tendsto (fun s : ℝ => ‖R i‖ * (C * Real.exp (-γ * s))) atTop (𝓝 0) := by
            have := (Real.tendsto_exp_atBot.comp
              (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hγ tendsto_id))).const_mul (‖R i‖ * C)
            simpa [mul_assoc, neg_mul] using this
          exact this
    exact transferAlgebra_isClosed.mem_of_tendsto hlim
      ((eventually_ge_atTop (0 : ℝ)).mono fun s _ => U_mem_transferAlgebra hi s)
  · -- L i t = lim_{ε → 0⁺} R i * exp (t • physical ε i)
    have hlim : Tendsto (fun ε : ℝ => R i * exp (t • physical ε i)) (𝓝[>] 0) (𝓝 (L i t)) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      have hη' : 0 < η / (‖R i‖ + 1) := by positivity
      obtain ⟨δ, hδ, hbd⟩ := single_dwell_slow_limit hM htpos hη' (H := t)
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      rw [dist_eq_norm, show R i * exp (t • physical ε i) - L i t =
          R i * (exp (t • physical ε i) - J i * exp (t • M i) * q i) by
          simp [L, mul_sub, Matrix.mul_assoc]]
      calc ‖R i * (exp (t • physical ε i) - J i * exp (t • M i) * q i)‖
          ≤ ‖R i‖ * ‖exp (t • physical ε i) - J i * exp (t • M i) * q i‖ := Matrix.l2_opNorm_mul _ _
        _ < (‖R i‖ + 1) * (η / (‖R i‖ + 1)) := by
            have h1 := hbd ε hε.1 hε.2 i hi t ⟨le_rfl, le_rfl⟩
            nlinarith [norm_nonneg (R i)]
        _ = η := mul_div_cancel₀ _ (by positivity)
    exact transferAlgebra_isClosed.mem_of_tendsto hlim
      (Eventually.of_forall fun ε => reset_mul_exp_phys_mem hi ε t)

lemma dwellActive_mem_transferAlgebra {i : Mode d} (hi : i ∈ K) (s a b z : ℝ) :
    R i * exp ((s - b) • F i) * exp ((b - a) • (F i + z • G i)) * exp (a • F i) ∈
      transferAlgebra K := by
  have h := reset_mul_prod_exp_mem hi (Hs := [(s - b) • F i, (b - a) • (F i + z • G i), a • F i])
    (by
      intro H hH
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      rcases hH with rfl | rfl | rfl
      · exact (Algebra.adjoin ℝ ({F i, G i} : Set (Mat d))).smul_mem F_mem_adjoin _
      · exact (Algebra.adjoin ℝ ({F i, G i} : Set (Mat d))).smul_mem (F_add_smul_G_mem_adjoin z) _
      · exact (Algebra.adjoin ℝ ({F i, G i} : Set (Mat d))).smul_mem F_mem_adjoin _)
  simpa [mul_assoc] using h

lemma dwellIntegrand_mem_transferAlgebra {i : Mode d} (hi : i ∈ K) (s u : ℝ) :
    R i * exp ((s - u) • F i) * G i * exp (u • F i) ∈ transferAlgebra K := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
  let ℬi := Algebra.adjoin ℝ ({F i, G i} : Set (Mat d))
  have hℬi_closed : IsClosed (ℬi : Set (Mat d)) := ℬi.toSubmodule.isClosed_of_finiteDimensional
  have hexp : ∀ H ∈ ℬi, exp H ∈ ℬi := fun H hH =>
    hℬi_closed.mem_of_tendsto (exp_series_hasSum_exp' (𝕂 := ℝ) H).tendsto_sum_nat
      (Eventually.of_forall fun N => ℬi.sum_mem fun k _ => ℬi.smul_mem (ℬi.pow_mem hH k) _)
  have hmem : exp ((s - u) • F i) * G i * exp (u • F i) ∈ ℬi :=
    ℬi.mul_mem (ℬi.mul_mem (hexp _ (ℬi.smul_mem F_mem_adjoin _)) G_mem_adjoin)
      (hexp _ (ℬi.smul_mem F_mem_adjoin _))
  simpa [mul_assoc] using reset_mul_pow_mem hi hmem

lemma dwellDeriv_mem_transferAlgebra {i : Mode d} (hi : i ∈ K) (s a b : ℝ) :
    R i * ∫ u in a..b, exp ((s - u) • F i) * G i * exp (u • F i) ∈ transferAlgebra K := by
  let f : ℝ → Mat d := fun u => R i * exp ((s - u) • F i) * G i * exp (u • F i)
  have heq : R i * ∫ u in a..b, exp ((s - u) • F i) * G i * exp (u • F i) = ∫ u in a..b, f u := by
    let LR : Mat d →L[ℝ] Mat d :=
      ({ toFun := fun X => R i * X
         map_add' := fun X Y => mul_add (R i) X Y
         map_smul' := fun c X => mul_smul_comm c (R i) X } : Mat d →ₗ[ℝ] Mat d).toContinuousLinearMap
    have hint : IntervalIntegrable (fun u => exp ((s - u) • F i) * G i * exp (u • F i)) volume a b :=
      ((((continuous_mat_exp_smul (F i)).comp (continuous_const.sub continuous_id)).mul
        continuous_const).mul (continuous_mat_exp_smul (F i))).intervalIntegrable a b
    have h := LR.intervalIntegral_comp_comm hint
    simpa [LR, f, mul_assoc] using h.symm
  rw [heq]
  have hmem : ∀ u, f u ∈ (transferAlgebra K).toSubmodule := fun u =>
    dwellIntegrand_mem_transferAlgebra hi s u
  have hcont : Continuous f := by
    have : Continuous (fun u : ℝ => R i * exp ((s - u) • F i) * G i * exp (u • F i)) :=
      ((continuous_const.mul ((continuous_mat_exp_smul (F i)).comp (continuous_const.sub continuous_id))).mul
        continuous_const).mul (continuous_mat_exp_smul (F i))
    exact this
  let S := (transferAlgebra K).toSubmodule
  haveI : IsClosed (S : Set (Mat d)) := transferAlgebra_isClosed
  have hzero : S.mkQ.toContinuousLinearMap (∫ u in a..b, f u) = 0 := by
    rw [← S.mkQ.toContinuousLinearMap.intervalIntegral_comp_comm (hcont.intervalIntegrable a b)]
    have hfun : (fun u => S.mkQ.toContinuousLinearMap (f u)) = fun _ => (0 : Mat d ⧸ S) := by
      ext u
      exact (Submodule.Quotient.mk_eq_zero S).mpr (hmem u)
    rw [hfun, intervalIntegral.integral_zero]
  exact (Submodule.Quotient.mk_eq_zero S).mp hzero

/-! ### Canonical induced operator on an invariant factor `V` -/

namespace Factor
variable {V : Factor d}

@[instance_reducible]
def factorNormedSpace {d : ℕ} (V : Factor d) :
    @NormedSpace ℝ V.Space _
      (@Submodule.Quotient.seminormedAddCommGroup (↥V.Y)
        (@NormedAddCommGroup.toSeminormedAddCommGroup (↥V.Y)
          (@AddSubgroupClass.normedAddCommGroup _ _ _ _ _ V.Y))
        ℝ _ _ V.lower) :=
  @Submodule.Quotient.normedSpace (↥V.Y)
    (@NormedAddCommGroup.toSeminormedAddCommGroup (↥V.Y)
      (@AddSubgroupClass.normedAddCommGroup _ _ _ _ _ V.Y))
    ℝ _ _ V.lower ℝ _
    { norm_smul_le := fun c x => by
        change ‖c • x.val‖ ≤ ‖c‖ * ‖x.val‖
        exact norm_smul_le c x.val } _ _

lemma factor_le_opNorm (T : V.Op) (v : V.Space) : ‖T v‖ ≤ ‖T‖ * ‖v‖ := by
  let _ := factorNormedSpace V
  exact T.le_opNorm v

lemma factor_opNorm_le_bound (T : V.Op) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : V.Space, ‖T v‖ ≤ C * ‖v‖) : ‖T‖ ≤ C := by
  let _ := factorNormedSpace V
  exact ContinuousLinearMap.opNorm_le_bound T hC h

lemma factor_opNorm_mul_le (S T : V.Op) : ‖S * T‖ ≤ ‖S‖ * ‖T‖ := by
  refine factor_opNorm_le_bound (S * T) (mul_nonneg (norm_nonneg S) (norm_nonneg T)) fun v => ?_
  calc ‖(S * T) v‖ = ‖S (T v)‖ := rfl
    _ ≤ ‖S‖ * ‖T v‖ := factor_le_opNorm S (T v)
    _ ≤ ‖S‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (factor_le_opNorm T v) (norm_nonneg S)
    _ = (‖S‖ * ‖T‖) * ‖v‖ := by ring

lemma factor_opNorm_smul (c : ℝ) (T : V.Op) : ‖c • T‖ = |c| * ‖T‖ := by
  let _ := factorNormedSpace V
  let _ : NormedRing V.Op := ContinuousLinearMap.toNormedRing
  let _ : NormedSpace ℝ V.Op := ContinuousLinearMap.toNormedSpace
  rw [norm_smul, Real.norm_eq_abs]

lemma factor_opNorm_add_le (S T : V.Op) : ‖S + T‖ ≤ ‖S‖ + ‖T‖ := by
  let _ := factorNormedSpace V
  let _ : NormedRing V.Op := ContinuousLinearMap.toNormedRing
  exact norm_add_le S T

lemma factor_opNorm_zero : ‖(0 : V.Op)‖ = 0 := by
  let _ := factorNormedSpace V
  let _ : NormedRing V.Op := ContinuousLinearMap.toNormedRing
  exact norm_zero

lemma factor_opNorm_nonneg (T : V.Op) : 0 ≤ ‖T‖ := by
  let _ := factorNormedSpace V
  let _ : NormedRing V.Op := ContinuousLinearMap.toNormedRing
  exact norm_nonneg T

/-- Opaque alias for the Euclidean quotient operator norm on `V.Op`, avoiding repeated
expansion of the `Norm V.Op` instance term in kernel checks and rewrite proofs. -/
def opNorm (T : V.Op) : ℝ := ‖T‖

lemma opNorm_eq (T : V.Op) : opNorm T = ‖T‖ := rfl

lemma opNorm_nonneg (T : V.Op) : 0 ≤ opNorm T := factor_opNorm_nonneg T

lemma opNorm_zero : opNorm (0 : V.Op) = 0 := factor_opNorm_zero

lemma opNorm_add_le (S T : V.Op) : opNorm (S + T) ≤ opNorm S + opNorm T :=
  factor_opNorm_add_le S T

lemma opNorm_mul_le (S T : V.Op) : opNorm (S * T) ≤ opNorm S * opNorm T :=
  factor_opNorm_mul_le S T

lemma opNorm_smul (c : ℝ) (T : V.Op) : opNorm (c • T) = |c| * opNorm T :=
  factor_opNorm_smul c T

lemma factor_proper_op (V : Factor d) : ProperSpace V.Op := by
  let _ := factorNormedSpace V
  exact FiniteDimensional.proper ℝ V.Op

lemma factor_continuous_mul (V : Factor d) :
    Continuous (fun p : V.Op × V.Op => p.1 * p.2) := by
  let _ := factorNormedSpace V
  let instR : NormedRing V.Op := ContinuousLinearMap.toNormedRing
  exact (@NonUnitalSeminormedRing.toIsTopologicalRing V.Op
    instR.toSeminormedRing.toNonUnitalSeminormedRing).toContinuousMul.continuous_mul

lemma factor_norm_continuous (V : Factor d) : Continuous (fun T : V.Op => ‖T‖) := by
  let _ := factorNormedSpace V
  let _ : NormedRing V.Op := ContinuousLinearMap.toNormedRing
  exact continuous_norm

lemma factor_tendsto_iff {α : Type*} {l : Filter α} (g : α → V.Op) (T : V.Op)
    (h : Tendsto (fun a => ‖g a - T‖) l (𝓝 0)) : Tendsto g l (𝓝 T) := by
  let _ := factorNormedSpace V
  let _ : NormedRing V.Op := ContinuousLinearMap.toNormedRing
  exact tendsto_iff_norm_sub_tendsto_zero.mpr h

lemma factor_deriv_eq (f : ℝ → V.Op) (L : V.Op)
    (h : Tendsto (fun z : ℝ => ‖z⁻¹ • (f z - f 0) - L‖) (𝓝[≠] 0) (𝓝 0)) :
    deriv f 0 = L := by
  let _ := factorNormedSpace V
  let instG : NormedAddCommGroup V.Op := ContinuousLinearMap.toNormedAddCommGroup
  let instN : NormedSpace ℝ V.Op := ContinuousLinearMap.toNormedSpace
  have hd : @HasDerivAt ℝ _ V.Op instG.toAddCommGroup
      instN.toModule instG.toUniformSpace.toTopologicalSpace _ f L 0 := by
    rw [@hasDerivAt_iff_tendsto_slope_zero ℝ _ V.Op instG instN]
    rw [@tendsto_iff_norm_sub_tendsto_zero _ V.Op instG.toSeminormedAddCommGroup]
    simpa [slope_def_module] using h
  exact @HasDerivAt.deriv ℝ _ V.Op instG instN f L 0 hd

/-- The canonical operator on `V.Space` induced by an element of `transferAlgebra K`. -/
def induced (hInv : Factor.Invariant K V) {X : Mat d} (hX : X ∈ transferAlgebra K) : V.Op :=
  (V.lower.mapQ V.lower
    ((act X).restrict fun {x} hx => (hInv X hX x).1 hx)
    (fun {x} hx => (hInv X hX x.val).2 hx)).toContinuousLinearMap

lemma induces_induced (hInv : Factor.Invariant K V) {X : Mat d} (hX : X ∈ transferAlgebra K) :
    V.Induces X (V.induced hInv hX) := fun y =>
  ⟨⟨act X y.val, (hInv X hX y.val).1 y.property⟩, rfl, rfl⟩

lemma induces_unique {X : Mat d} {T₁ T₂ : V.Op}
    (h₁ : V.Induces X T₁) (h₂ : V.Induces X T₂) : T₁ = T₂ := by
  ext v
  obtain ⟨y, rfl⟩ := V.lower.mkQ_surjective v
  obtain ⟨z₁, hz₁, heq₁⟩ := h₁ y
  obtain ⟨z₂, hz₂, heq₂⟩ := h₂ y
  have hz : z₁ = z₂ := Subtype.ext (hz₁.trans hz₂.symm)
  rw [← heq₁, ← heq₂, hz]

lemma induces_one : V.Induces (1 : Mat d) (1 : V.Op) := fun y =>
  ⟨y, by ext j; simp [act], rfl⟩

lemma induces_zero : V.Induces (0 : Mat d) (0 : V.Op) := fun y =>
  ⟨0, by ext j; simp [act], by simp⟩

lemma induces_add {X Y : Mat d} {TX TY : V.Op}
    (hX : V.Induces X TX) (hY : V.Induces Y TY) : V.Induces (X + Y) (TX + TY) := fun y => by
  obtain ⟨zx, hzx, hqx⟩ := hX y
  obtain ⟨zy, hzy, hqy⟩ := hY y
  exact ⟨zx + zy, by simp [hzx, hzy, act, map_add], by rw [map_add, hqx, hqy]; rfl⟩

lemma induces_sub {X Y : Mat d} {TX TY : V.Op}
    (hX : V.Induces X TX) (hY : V.Induces Y TY) : V.Induces (X - Y) (TX - TY) := fun y => by
  obtain ⟨zx, hzx, hqx⟩ := hX y
  obtain ⟨zy, hzy, hqy⟩ := hY y
  exact ⟨zx - zy, by simp [hzx, hzy, act, map_sub], by rw [map_sub, hqx, hqy]; rfl⟩

lemma induces_smul (c : ℝ) {X : Mat d} {TX : V.Op}
    (hX : V.Induces X TX) : V.Induces (c • X) (c • TX) := fun y => by
  obtain ⟨zx, hzx, hqx⟩ := hX y
  exact ⟨c • zx, by simp [hzx, act, map_smul], by rw [map_smul, hqx]; rfl⟩

lemma induces_mul {X Y : Mat d} {TX TY : V.Op}
    (hX : V.Induces X TX) (hY : V.Induces Y TY) : V.Induces (X * Y) (TX * TY) := fun y => by
  obtain ⟨zy, hzy, hqy⟩ := hY y
  obtain ⟨zx, hzx, hqx⟩ := hX zy
  refine ⟨zx, ?_, ?_⟩
  · rw [hzx, hzy]
    change Matrix.toEuclideanLin X (Matrix.toEuclideanLin Y y.val) =
      Matrix.toEuclideanLin (X * Y) y.val
    ext j; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
  · rw [hqx, hqy]; rfl

lemma induces_pow {X : Mat d} {TX : V.Op} (hX : V.Induces X TX) (k : ℕ) :
    V.Induces (X ^ k) (TX ^ k) := by
  induction k with
  | zero => simpa using induces_one
  | succ k ih => simpa [pow_succ] using induces_mul ih hX

lemma norm_le_of_induces {X : Mat d} {T : V.Op} (hT : V.Induces X T) : ‖T‖ ≤ ‖X‖ := by
  let _ := factorNormedSpace V
  refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg X) fun v => ?_
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hδ : 0 < ε / (‖X‖ + 1) := by positivity
  obtain ⟨y, rfl, hy_norm⟩ := Submodule.Quotient.norm_mk_lt v hδ
  obtain ⟨z, hz, hqz⟩ := hT y
  have h1 : ‖T (Submodule.Quotient.mk y)‖ ≤ ‖z‖ := by
    have heq : T (Submodule.Quotient.mk y) = Submodule.Quotient.mk z := hqz.symm
    rw [heq]; exact Submodule.Quotient.norm_mk_le V.lower z
  have h2 : ‖z‖ ≤ ‖X‖ * ‖y‖ := by
    have hle := (toCLM X).le_opNorm y.val
    rw [norm_toCLM] at hle
    have hz' : ‖z‖ = ‖toCLM X y.val‖ := by change ‖z.val‖ = _; rw [hz]; rfl
    exact hz'.le.trans hle
  have h3 : ‖X‖ * ‖y‖ ≤ ‖X‖ * (‖(Submodule.Quotient.mk y : V.Space)‖ + ε / (‖X‖ + 1)) :=
    mul_le_mul_of_nonneg_left hy_norm.le (norm_nonneg X)
  have h4 : ‖X‖ * (ε / (‖X‖ + 1)) < ε := by
    have : ‖X‖ * (ε / (‖X‖ + 1)) < (‖X‖ + 1) * (ε / (‖X‖ + 1)) :=
      mul_lt_mul_of_pos_right (by linarith) hδ
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have h3' : ‖X‖ * (‖(Submodule.Quotient.mk y : V.Space)‖ + ε / (‖X‖ + 1)) =
      ‖X‖ * ‖(Submodule.Quotient.mk y : V.Space)‖ + ‖X‖ * (ε / (‖X‖ + 1)) := mul_add _ _ _
  exact lt_of_le_of_lt (h1.trans (h2.trans h3)) (by rw [h3']; exact add_lt_add_right h4 _)

lemma gelfandRadius_le_of_induces {X : Mat d} {T : V.Op} (hT : V.Induces X T) :
    gelfandRadius T ≤ gelfandRadius (toCLM X) := by
  refine le_of_tendsto_of_tendsto (tendsto_gelfandRadius T) (tendsto_gelfandRadius (toCLM X))
    (Eventually.of_forall fun k => ?_)
  dsimp
  refine Real.rpow_le_rpow (norm_nonneg (T ^ k)) ?_ (by positivity)
  rw [← toCLM_pow, norm_toCLM]
  exact norm_le_of_induces (induces_pow hT k)

/-- Continuous linear map sending `X ∈ transferAlgebra K` to its induced operator on `V`. -/
def inducedMap (hInv : Factor.Invariant K V) : (transferAlgebra K) →L[ℝ] V.Op :=
  ({ toFun := fun X => V.induced hInv X.property
     map_add' := fun X Y => induces_unique (induces_induced hInv _)
       (induces_add (induces_induced hInv X.property) (induces_induced hInv Y.property))
     map_smul' := fun c X => induces_unique (induces_induced hInv _)
       (induces_smul c (induces_induced hInv X.property)) } :
    (transferAlgebra K) →ₗ[ℝ] V.Op).toContinuousLinearMap

lemma norm_inducedMap_apply_le (hInv : Factor.Invariant K V) (X : transferAlgebra K) :
    ‖V.inducedMap hInv X‖ ≤ ‖X.val‖ :=
  norm_le_of_induces (induces_induced hInv X.property)

lemma induces_tendsto (hInv : Factor.Invariant K V) {α : Type*} {l : Filter α}
    {f : α → Mat d} {X : Mat d} {g : α → V.Op} {T : V.Op}
    (hf : ∀ a, f a ∈ transferAlgebra K) (hX : X ∈ transferAlgebra K)
    (hlim : Tendsto f l (𝓝 X)) (hg : ∀ a, V.Induces (f a) (g a))
    (hT : V.Induces X T) :
    Tendsto g l (𝓝 T) := by
  let _ := factorNormedSpace V
  refine factor_tendsto_iff g T ?_
  refine squeeze_zero (g := fun a => ‖f a - X‖) (fun a => norm_nonneg (g a - T)) (fun a => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
  exact norm_le_of_induces (induces_sub (hg a) hT)

lemma induces_variation (hInv : Factor.Invariant K V) (w : Word K) :
    V.Induces (variation w)
      (deriv (fun z => V.induced hInv (Yword_mem_transferAlgebra w z)) 0) := by
  let _ := factorNormedSpace V
  have hdiff : DifferentiableAt ℝ (Yword w) 0 := by
    by_cases hd0 : d = 0
    · subst hd0
      have hc : Yword w = fun _ => 1 := funext fun _ => Subsingleton.elim _ _
      rw [hc]; exact differentiableAt_const (𝕜 := ℝ) (1 : Mat 0)
    · have _ : NeZero d := ⟨hd0⟩
      induction w with
      | nil =>
        have hY : Yword ([] : Word K) = fun _ : ℝ => (1 : Mat d) := by ext z; simp [Yword]
        rw [hY]
        exact (hasDerivAt_const (0 : ℝ) (1 : Mat d)).differentiableAt
      | cons a w ih =>
        have heq : Yword (a :: w) = fun z => Yword w z *
            (R a.1.val * exp (a.2.val • (F a.1.val + z • G a.1.val))) :=
          funext fun z => product_cons (fun i => F i + z • G i) a w
        rw [heq]
        exact ih.mul ((differentiableAt_const _).mul
          (hasDerivAt_exp_line (F a.1.val) (G a.1.val) a.2.val 0).differentiableAt)
  have hslope : Tendsto (fun z : ℝ => ‖z⁻¹ • (Yword w z - Yword w 0) - variation w‖)
      (𝓝[≠] 0) (𝓝 0) := by
    have h := tendsto_iff_norm_sub_tendsto_zero.mp
      (hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt)
    simpa [variation, slope_def_module] using h
  have hderiv_eq : deriv (fun z => V.induced hInv (Yword_mem_transferAlgebra w z)) 0 =
      V.induced hInv (variation_mem_transferAlgebra w) := by
    refine factor_deriv_eq _ _ ?_
    refine squeeze_zero (g := fun z : ℝ => ‖z⁻¹ • (Yword w z - Yword w 0) - variation w‖)
      (fun z => norm_nonneg (z⁻¹ • (V.induced hInv (Yword_mem_transferAlgebra w z) -
        V.induced hInv (Yword_mem_transferAlgebra w 0)) -
        V.induced hInv (variation_mem_transferAlgebra w))) (fun z => ?_) hslope
    exact norm_le_of_induces
      (induces_sub
        (induces_smul z⁻¹
          (induces_sub (induces_induced hInv (Yword_mem_transferAlgebra w z))
            (induces_induced hInv (Yword_mem_transferAlgebra w 0))))
        (induces_induced hInv (variation_mem_transferAlgebra w)))
  rw [hderiv_eq]
  exact induces_induced hInv (variation_mem_transferAlgebra w)

end Factor

/-! ### The whole-space factor `whole hd` -/

lemma whole_invariant (hd : 2 ≤ d) : Factor.Invariant K (whole hd) := fun _ _ _ =>
  ⟨fun _ => trivial, fun hx => by
    change _ = 0 at hx
    change act _ _ = 0
    simp [hx, act]⟩

lemma whole_norm_eq (hd : 2 ≤ d) {X : Mat d} {T : (whole hd).Op}
    (hT : (whole hd).Induces X T) : ‖T‖ = ‖X‖ := by
  apply le_antisymm (Factor.norm_le_of_induces hT)
  rw [← norm_toCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => ?_
  let y : (whole hd).Y := ⟨x, trivial⟩
  obtain ⟨z, hz, hqz⟩ := hT y
  have hmk_eq : ∀ w : (whole hd).Y, ‖(whole hd).lower.mkQ w‖ = ‖w.val‖ := fun w => by
    have h1 : ‖(Submodule.Quotient.mk w : (whole hd).Space)‖ =
        Metric.infDist w ((whole hd).lower : Set (whole hd).Y) :=
      QuotientAddGroup.norm_mk w
    change ‖(Submodule.Quotient.mk w : (whole hd).Space)‖ = ‖w.val‖
    rw [h1]
    have hbot : ((whole hd).lower : Set (whole hd).Y) = {0} := by
      ext u; constructor
      · intro hu; exact Subtype.ext hu
      · rintro rfl; exact Submodule.zero_mem _
    rw [hbot, Metric.infDist_singleton, dist_zero_right]; rfl
  calc ‖toCLM X x‖ = ‖z.val‖ := by rw [hz]; rfl
    _ = ‖(whole hd).lower.mkQ z‖ := (hmk_eq z).symm
    _ = ‖T ((whole hd).lower.mkQ y)‖ := by rw [hqz]
    _ ≤ ‖T‖ * ‖(whole hd).lower.mkQ y‖ := Factor.factor_le_opNorm T _
    _ = ‖T‖ * ‖x‖ := by rw [hmk_eq y]

lemma whole_bounded_quotientFast (hd : 2 ≤ d) (hB : Bounded (fastSet K)) :
    Bounded (quotientFast K (whole hd)) := by
  obtain ⟨c, hc⟩ := hB
  refine ⟨c, fun T hT => ?_⟩
  refine closure_minimal (s := {T | ∃ w : Word K, (whole hd).Induces (Yword w 0) T})
    (t := {T | ‖T‖ ≤ c}) ?_ (isClosed_le (Factor.factor_norm_continuous (whole hd)) continuous_const) hT
  rintro _ ⟨w, hw⟩
  change ‖_‖ ≤ c
  rw [whole_norm_eq hd hw]
  have hmem : Yword w 0 ∈ fastSet K := by
    change product (fun j => F j + (0 : ℝ) • G j) w ∈ fastSet K
    rw [product_zero_eq_fast]
    induction w.reverse with
    | nil => exact one_mem_fastSet
    | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons]
      exact fastSet_mul_mem (U_mem_fastSet a.1.property a.2.property.le) ih
  exact hc _ hmem

/-! ### Properties of `quotientFast K V` -/

lemma one_mem_quotientFast (V : Factor d) : (1 : V.Op) ∈ quotientFast K V :=
  subset_closure ⟨[], by simpa [Yword] using Factor.induces_one⟩

lemma mul_mem_quotientFast (V : Factor d) {T₁ T₂ : V.Op}
    (h₁ : T₁ ∈ quotientFast K V) (h₂ : T₂ ∈ quotientFast K V) :
    T₁ * T₂ ∈ quotientFast K V :=
  map_mem_closure₂ (Factor.factor_continuous_mul V) h₁ h₂ fun _ ⟨w₁, hw₁⟩ _ ⟨w₂, hw₂⟩ =>
    ⟨w₂ ++ w₁, by simpa [Yword, product_append] using Factor.induces_mul hw₁ hw₂⟩

lemma U_induced_mem_quotientFast {V : Factor d} (hInv : Factor.Invariant K V)
    {i : Mode d} (hi : i ∈ K) {s : ℝ} (hs : 0 ≤ s) :
    V.induced hInv (U_mem_transferAlgebra hi s) ∈ quotientFast K V := by
  have hlim : Tendsto (fun η : ℝ => V.induced hInv (U_mem_transferAlgebra hi (s + η)))
      (𝓝[>] 0) (𝓝 (V.induced hInv (U_mem_transferAlgebra hi s))) := by
    refine Factor.induces_tendsto hInv (fun η => U_mem_transferAlgebra hi (s + η))
      (U_mem_transferAlgebra hi s) ?_
      (fun η => Factor.induces_induced hInv _)
      (Factor.induces_induced hInv _)
    have hc : Continuous (fun η : ℝ => U i (s + η)) := by
      unfold U
      exact continuous_const.mul ((continuous_mat_exp_smul (F i)).comp (continuous_const.add continuous_id))
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim (Filter.mem_of_superset self_mem_nhdsWithin fun η hη => ?_)
  exact ⟨[(⟨i, hi⟩, ⟨s + η, Set.mem_Ioi.mpr (by
    have hη' : 0 < η := Set.mem_Ioi.mp hη
    linarith)⟩)], by
    simpa [Yword, U] using Factor.induces_induced hInv (U_mem_transferAlgebra hi (s + η))⟩

lemma L0_induced_mem_quotientFast (hM : Model K) {V : Factor d} (hInv : Factor.Invariant K V)
    {i : Mode d} (hi : i ∈ K) :
    V.induced hInv (L_mem_transferAlgebra hM hi le_rfl) ∈ quotientFast K V := by
  obtain ⟨C, γ, hC, hγ, hbd⟩ := single_dwell_fast_decay hM
  have hlim : Tendsto (fun s : ℝ => V.induced hInv (U_mem_transferAlgebra hi s))
      atTop (𝓝 (V.induced hInv (L_mem_transferAlgebra hM hi le_rfl))) := by
    refine Factor.induces_tendsto hInv (fun s => U_mem_transferAlgebra hi s)
      (L_mem_transferAlgebra hM hi le_rfl) ?_
      (fun s => Factor.induces_induced hInv _)
      (Factor.induces_induced hInv _)
    rw [show L i 0 = R i * proj i by simp [L, proj, Matrix.mul_assoc]]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun s : ℝ => ‖R i‖ * (C * Real.exp (-γ * s)))
      (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun s hs => ?_) ?_
    · rw [show U i s - R i * proj i = R i * (exp (s • F i) - proj i) by simp [U, mul_sub]]
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (hbd i hi s hs) (norm_nonneg _))
    · have := (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hγ tendsto_id))).const_mul (‖R i‖ * C)
      simpa [mul_assoc, neg_mul] using this
  exact isClosed_closure.mem_of_tendsto hlim
    ((eventually_ge_atTop (0 : ℝ)).mono fun s hs => U_induced_mem_quotientFast hInv hi hs)

lemma isCompact_quotientFast {V : Factor d} (hB : Bounded (quotientFast K V)) :
    IsCompact (quotientFast K V) := by
  obtain ⟨c, hc⟩ := hB
  have := Factor.factor_proper_op V
  exact (isCompact_closedBall (0 : V.Op) c).of_isClosed_subset isClosed_closure
    (fun T hT => by rw [Metric.mem_closedBall]; exact (dist_zero_right T).trans_le (hc T hT))

/-! ### `IsNormOn` equivalence and Hahn-Banach supporting functionals -/

lemma nontrivial_factor_space (V : Factor d) : Nontrivial V.Space := by
  obtain ⟨x, hxY, hxZ⟩ := IsConcreteLE.exists_of_lt V.proper
  refine ⟨⟨V.lower.mkQ ⟨x, hxY⟩, 0, fun h => hxZ ?_⟩⟩
  exact (Submodule.Quotient.mk_eq_zero V.lower).mp h

lemma isNormOn_equiv_norm (V : Factor d) {N : V.Space → ℝ} (hN : IsNormOn V N) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ x : V.Space, C₁ * ‖x‖ ≤ N x ∧ N x ≤ C₂ * ‖x‖ := by
  let _ := Factor.factorNormedSpace V
  have := nontrivial_factor_space V
  -- Upper bound via a finite basis of V.Space
  let b := Module.finBasis ℝ V.Space
  have hcoord : ∃ M : ℝ, 0 < M ∧ ∀ x : V.Space, ∑ i, |b.repr x i| ≤ M * ‖x‖ := by
    let f : V.Space →ₗ[ℝ] (Fin (Module.finrank ℝ V.Space) → ℝ) := b.equivFun.toLinearMap
    let fc := f.toContinuousLinearMap
    refine ⟨(Module.finrank ℝ V.Space : ℝ) * ‖fc‖ + 1, by positivity, fun x => ?_⟩
    calc ∑ i, |b.repr x i|
        ≤ ∑ _ : Fin (Module.finrank ℝ V.Space), ‖fc x‖ :=
          Finset.sum_le_sum fun i _ => by
            rw [← Real.norm_eq_abs]
            exact norm_le_pi_norm (fc x) i
      _ = (Module.finrank ℝ V.Space : ℝ) * ‖fc x‖ := by simp
      _ ≤ (Module.finrank ℝ V.Space : ℝ) * (‖fc‖ * ‖x‖) := by gcongr; exact fc.le_opNorm x
      _ ≤ ((Module.finrank ℝ V.Space : ℝ) * ‖fc‖ + 1) * ‖x‖ := by
          nlinarith [norm_nonneg x]
  obtain ⟨M, hM, hM_bd⟩ := hcoord
  have hsum_N : ∀ (s : Finset (Fin (Module.finrank ℝ V.Space))) (g : _ → V.Space),
      N (∑ i ∈ s, g i) ≤ ∑ i ∈ s, N (g i) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [hN.1]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (hN.2.2.1 _ _).trans (add_le_add le_rfl ih)
  let Bmax : ℝ := ∑ i, N (b i)
  let C₂ : ℝ := M * (Bmax + 1)
  have hN_nn : ∀ x, 0 ≤ N x := fun x => by
    by_cases hx : x = 0
    · rw [hx, hN.1]
    · exact (hN.2.1 x hx).le
  have hupper : ∀ x : V.Space, N x ≤ C₂ * ‖x‖ := fun x => by
    have hrepr : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
    calc N x = N (∑ i, b.repr x i • b i) := by rw [← hrepr]
      _ ≤ ∑ i, N (b.repr x i • b i) := hsum_N Finset.univ _
      _ = ∑ i, |b.repr x i| * N (b i) := Finset.sum_congr rfl fun i _ => hN.2.2.2 _ _
      _ ≤ ∑ i, |b.repr x i| * (Bmax + 1) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hle := Finset.single_le_sum (fun j _ => hN_nn (b j)) (Finset.mem_univ i)
          linarith
      _ = (∑ i, |b.repr x i|) * (Bmax + 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ (M * ‖x‖) * (Bmax + 1) := mul_le_mul_of_nonneg_right (hM_bd x) (by
          have : 0 ≤ Bmax := Finset.sum_nonneg fun i _ => hN_nn (b i); linarith)
      _ = C₂ * ‖x‖ := by ring
  have hcont_N : Continuous N := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨C₂, by
      have : 0 ≤ Bmax := Finset.sum_nonneg fun i _ => hN_nn (b i)
      positivity⟩) fun x y => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    have h1 : N x - N y ≤ N (x - y) := by
      have := hN.2.2.1 (x - y) y; rw [sub_add_cancel] at this; linarith
    have h2 : N y - N x ≤ N (x - y) := by
      have := hN.2.2.1 (y - x) x; rw [sub_add_cancel] at this
      have hneg : N (y - x) = N (x - y) := by
        rw [show y - x = (-1 : ℝ) • (x - y) by simp, hN.2.2.2]; simp
      linarith
    exact (abs_le.mpr ⟨by linarith, h1⟩).trans (hupper (x - y))
  have := FiniteDimensional.proper ℝ V.Space
  have hsmul_le : ∀ (c : ℝ) (w : V.Space), ‖c • w‖ ≤ |c| * ‖w‖ := fun c w => by
    have h := (Factor.factorNormedSpace V).norm_smul_le c w
    exact h
  have hunit_of_ne : ∀ x : V.Space, x ≠ 0 → ‖x‖⁻¹ • x ∈ Metric.sphere (0 : V.Space) 1 := by
    intro x hx
    rw [Metric.mem_sphere]
    have h1 : dist (‖x‖⁻¹ • x) (0 : V.Space) = ‖‖x‖⁻¹ • x‖ := dist_zero_right _
    rw [h1]
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hle1 : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
      calc ‖‖x‖⁻¹ • x‖ ≤ |‖x‖⁻¹| * ‖x‖ := hsmul_le _ _
        _ = ‖x‖⁻¹ * ‖x‖ := by rw [abs_of_pos (inv_pos.mpr hpos)]
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    have hle2 : 1 ≤ ‖‖x‖⁻¹ • x‖ := by
      have h := hsmul_le (‖x‖ : ℝ) (‖x‖⁻¹ • x)
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, abs_of_pos hpos] at h
      nlinarith
    exact le_antisymm hle1 hle2
  have hS_ne : (Metric.sphere (0 : V.Space) 1).Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V.Space)
    exact ⟨‖v‖⁻¹ • v, hunit_of_ne v hv⟩
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : V.Space) 1).exists_isMinOn hS_ne
    hcont_N.continuousOn
  have hx₀_ne : x₀ ≠ 0 := by
    intro h; rw [h, Metric.mem_sphere] at hx₀
    have h0 : dist (0 : V.Space) 0 = 0 := dist_self 0
    linarith
  let C₁ : ℝ := N x₀
  have hC₁ : 0 < C₁ := hN.2.1 x₀ hx₀_ne
  refine ⟨C₁, C₂, hC₁, by
    have : 0 ≤ Bmax := Finset.sum_nonneg fun i _ => hN_nn (b i)
    positivity, fun x => ⟨?_, hupper x⟩⟩
  by_cases hx : x = 0
  · rw [hx, hN.1]
    have h0 : ‖(0 : V.Space)‖ = 0 := norm_zero
    rw [h0, mul_zero]
  · have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : V.Space) 1 := hunit_of_ne x hx
    have hle : C₁ ≤ N (‖x‖⁻¹ • x) := hmin hunit
    rw [hN.2.2.2] at hle
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [abs_of_pos (inv_pos.mpr hpos)] at hle
    have := mul_le_mul_of_nonneg_right hle hpos.le
    calc C₁ * ‖x‖ ≤ (‖x‖⁻¹ * N x) * ‖x‖ := this
      _ = N x * (‖x‖⁻¹ * ‖x‖) := by ring
      _ = N x := by rw [inv_mul_cancel₀ hpos.ne', mul_one]

lemma unitDual_le {V : Factor d} {N : V.Space → ℝ} (hN : IsNormOn V N)
    {p : V.Space →ₗ[ℝ] ℝ} (hp : UnitDual V N p) (y : V.Space) :
    |p y| ≤ N y := by
  by_cases hy : y = 0
  · simp [hy, hN.1]
  · have hpos : 0 < N y := hN.2.1 y hy
    have hmem : |(p ((N y)⁻¹ • y))| ∈ {r : ℝ | ∃ z, N z ≤ 1 ∧ r = |p z|} :=
      ⟨(N y)⁻¹ • y, by rw [hN.2.2.2, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'], rfl⟩
    have hle : |p ((N y)⁻¹ • y)| ≤ 1 := hp.2 hmem
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)] at hle
    have := mul_le_mul_of_nonneg_left hle hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at this

/-- Wrapper carrying the `NormedAddCommGroup` and `NormedSpace ℝ` induced by `IsNormOn V N`. -/
@[ext] structure WithNorm (V : Factor d) (N : V.Space → ℝ) where
  val : V.Space

/-- Hahn-Banach supporting functional: for any nonzero `y`, there exists `p` with
`UnitDual V N p` and `p y = N y`. -/
lemma exists_unitDual_supporting (V : Factor d) {N : V.Space → ℝ} (hN : IsNormOn V N)
    {y : V.Space} (hy : y ≠ 0) :
    ∃ p : V.Space →ₗ[ℝ] ℝ, UnitDual V N p ∧ p y = N y := by
  have hN_neg : ∀ x : V.Space, N (-x) = N x := fun x => by
    rw [show -x = (-1 : ℝ) • x by simp, hN.2.2.2]; simp
  let _ : AddCommGroup (WithNorm V N) :=
    (Equiv.mk WithNorm.val WithNorm.mk (fun _ => rfl) (fun _ => rfl)).addCommGroup
  let _ : Norm (WithNorm V N) := ⟨fun x => N x.val⟩
  let _ : Dist (WithNorm V N) := ⟨fun x y => N (x.val - y.val)⟩
  let _ : NormedAddCommGroup (WithNorm V N) :=
    { dist_self := fun x => by change N (x.val - x.val) = 0; simp [hN.1]
      dist_comm := fun x y => by
        change N (x.val - y.val) = N (y.val - x.val)
        rw [show x.val - y.val = -(y.val - x.val) by abel, hN_neg]
      dist_triangle := fun x y z => by
        change N (x.val - z.val) ≤ N (x.val - y.val) + N (y.val - z.val)
        rw [show x.val - z.val = (x.val - y.val) + (y.val - z.val) by abel]
        exact hN.2.2.1 _ _
      eq_of_dist_eq_zero := fun {x y} h => by
        change N (x.val - y.val) = 0 at h
        have hsub : x.val - y.val = 0 := by
          by_contra hne; exact (hN.2.1 _ hne).ne' h
        exact WithNorm.ext (sub_eq_zero.mp hsub)
      dist_eq := fun x y => by
        change N (x.val - y.val) = N (-x.val + y.val)
        rw [show x.val - y.val = -(-x.val + y.val) by abel, hN_neg] }
  let _ : Module ℝ (WithNorm V N) :=
    { smul := fun c x => ⟨c • x.val⟩
      one_smul := fun x => WithNorm.ext (one_smul ℝ x.val)
      mul_smul := fun c₁ c₂ x => WithNorm.ext (mul_smul c₁ c₂ x.val)
      smul_zero := fun c => WithNorm.ext (smul_zero c)
      smul_add := fun c x y => WithNorm.ext (smul_add c x.val y.val)
      add_smul := fun c₁ c₂ x => WithNorm.ext (add_smul c₁ c₂ x.val)
      zero_smul := fun x => WithNorm.ext (zero_smul ℝ x.val) }
  let _ : NormedSpace ℝ (WithNorm V N) :=
    { norm_smul_le := fun c x => by
        change N (c • x.val) ≤ |c| * N x.val
        exact (hN.2.2.2 c x.val).le }
  let y' : WithNorm V N := ⟨y⟩
  have hy' : ‖y'‖ ≠ 0 := (hN.2.1 y hy).ne'
  obtain ⟨f, hf_norm, hf_val⟩ := exists_dual_vector ℝ y' hy'
  let p : V.Space →ₗ[ℝ] ℝ :=
    { toFun := fun x => f ⟨x⟩
      map_add' := fun x₁ x₂ => by
        change f (⟨x₁⟩ + ⟨x₂⟩) = f ⟨x₁⟩ + f ⟨x₂⟩
        exact map_add f ⟨x₁⟩ ⟨x₂⟩
      map_smul' := fun c x => by
        change f (c • ⟨x⟩) = c * f ⟨x⟩
        simp [smul_eq_mul] }
  have hNy : 0 < N y := hN.2.1 y hy
  have hf_val' : f y' = N y := hf_val
  refine ⟨p, ?_, hf_val'⟩
  refine ⟨⟨(N y)⁻¹ • y, ?_, ?_⟩, ?_⟩
  · rw [hN.2.2.2, abs_of_pos (inv_pos.mpr hNy), inv_mul_cancel₀ hNy.ne']
  · change 1 = |f ⟨(N y)⁻¹ • y⟩|
    rw [show (⟨(N y)⁻¹ • y⟩ : WithNorm V N) = (N y)⁻¹ • y' from rfl,
      map_smul, hf_val', smul_eq_mul, inv_mul_cancel₀ hNy.ne', abs_one]
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : |f ⟨z⟩| ≤ ‖f‖ * N z := by
      have h2 := f.le_opNorm ⟨z⟩
      change |f ⟨z⟩| ≤ ‖f‖ * N z at h2
      exact h2
    rw [hf_norm, one_mul] at h1
    exact h1.trans hz

end AlgebraMem
end ImpulsiveProof

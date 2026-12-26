module
public import Contact43.Expansion

/-!
# Upper bound for all completed words from an admissible rate (Theorem 4.3, eq. (4.6))

Given any admissible pair `(b, N)` on an invariant factor `V` with bounded `quotientFast K V`
and any `r > b`, proves:
1. `short_word_bound`: for `S = duration w ≥ S₀` and `t = ε * S ≤ h`, `N(Y_w(ε)^V x) ≤ e^{r t} N(x)`.
2. `long_single_dwell_bound`: for a single dwell of physical length `t ≥ h/2`,
   `N(Y_[(i,s)](ε)^V x) ≤ e^{r' t} N(x)` for small `ε`.
3. `group_dwells_upper`: grouping dwells yields `‖Y_w(ε)^V‖ ≤ c * e^{r ε duration w}` for all `w`.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace ImpulsiveProof

variable {d : ℕ} {K : Set (Mode d)}

/-- Helper: `s • (F i + ε • G i) = (ε * s) • physical ε i` for `ε ≠ 0`. -/
lemma fast_smul_eq_phys {ε : ℝ} (hε : ε ≠ 0) (i : Mode d) (s : ℝ) :
    s • (F i + ε • G i) = (ε * s) • physical ε i := by
  simp only [physical, smul_add, smul_smul]
  congr 2
  · field_simp [hε]
  · ring

/-- Helper: `Yword [a] ε = R a.1.val * exp ((ε * a.2.val) • physical ε a.1.val)`. -/
lemma Yword_singleton_eq_phys {ε : ℝ} (hε : ε ≠ 0) (a : K × Set.Ioi (0 : ℝ)) :
    Yword [a] ε = R a.1.val * exp ((ε * a.2.val) • physical ε a.1.val) := by
  simp [Yword, product_singleton, fast_smul_eq_phys hε]

/-- Upper bound for words that are long in fast time and short in physical time. -/
lemma short_word_bound {K : Set (Mode d)} (hM : Model K) {V : Factor d}
    (hInv : Factor.Invariant K V) (hB : Bounded (quotientFast K V))
    {b r : ℝ} (hbr : b < r) {N : V.Space → ℝ} (hN : IsNormOn V N)
    (hU : ∀ i ∈ K, ∀ s : ℝ, 0 ≤ s → ∃ T : V.Op, V.Induces (U i s) T ∧ ∀ x, N (T x) ≤ N x)
    (hD : ∀ pair ∈ driftPairs K V, ∀ (x : V.Space) (p : V.Space →ₗ[ℝ] ℝ),
      N x = 1 → UnitDual V N p → p (pair.1 x) = 1 → p (pair.2 x) ≤ b) :
    ∃ S₀ h : ℝ, 0 < S₀ ∧ 0 < h ∧ ∀ (ε : ℝ), 0 < ε → ∀ w : Word K,
      S₀ ≤ duration w → ε * duration w ≤ h →
      ∀ x : V.Space, N (V.induced hInv (Yword_mem_transferAlgebra w ε) x) ≤
        Real.exp (r * ε * duration w) * N x := by
  let _ := Factor.factorNormedSpace V
  let _ : NormedRing V.Op := ContinuousLinearMap.toNormedRing
  let _ : NormedSpace ℝ V.Op := ContinuousLinearMap.toNormedSpace
  obtain ⟨C₁, C₂, hC₁, hC₂, hequiv⟩ := isNormOn_equiv_norm V hN
  obtain ⟨K₀, hK₀, hexp⟩ := lemma_expand_word hM hInv hB
  -- First show every completed unperturbed word `Yword w 0` is N-nonexpansive
  have hU_word : ∀ w : Word K, ∀ x : V.Space,
      N (V.induced hInv (Yword_mem_transferAlgebra w 0) x) ≤ N x := by
    intro w
    induction w with
    | nil =>
      intro x
      have h1 : V.induced hInv (Yword_mem_transferAlgebra [] 0) = 1 :=
        Factor.induces_unique (Factor.induces_induced hInv _)
          (by simpa [Yword] using Factor.induces_one)
      rw [h1]; exact le_rfl
    | cons a rest ih =>
      intro x
      obtain ⟨Ta, hTa, hTa_ne⟩ := hU a.1.val a.1.property a.2.val a.2.property.le
      have heq : V.induced hInv (Yword_mem_transferAlgebra (a :: rest) 0) =
          V.induced hInv (Yword_mem_transferAlgebra rest 0) * Ta :=
        Factor.induces_unique (Factor.induces_induced hInv _) (by
          rw [Yword, product_cons]
          exact Factor.induces_mul (Factor.induces_induced hInv _)
            (by simpa [U] using hTa))
      rw [heq]; exact (ih (Ta x)).trans (hTa_ne x)
  have hN_nn : ∀ x, 0 ≤ N x := fun x =>
    (mul_nonneg hC₁.le (norm_nonneg x)).trans (hequiv x).1
  by_contra! hnot
  have hseq : ∀ n : ℕ, ∃ (ε : ℝ) (w : Word K) (x : V.Space) (p : V.Space →L[ℝ] ℝ),
      0 < ε ∧ (n + 1 : ℝ) ≤ duration w ∧ ε * duration w ≤ ((n + 1 : ℕ) : ℝ)⁻¹ ∧
      N x = 1 ∧ UnitDual V N p.toLinearMap ∧
      Real.exp (r * ε * duration w) <
        p (V.induced hInv (Yword_mem_transferAlgebra w ε) x) := by
    intro n
    obtain ⟨ε, hε, w, hdur, hphys, x0, hgt⟩ :=
      hnot (n + 1 : ℝ) (((n + 1 : ℕ) : ℝ)⁻¹) (by positivity) (by positivity)
    have hx0_ne : x0 ≠ 0 := by
      intro h0; rw [h0, map_zero, hN.1, mul_zero] at hgt; exact lt_irrefl 0 hgt
    have hNx0 : 0 < N x0 := hN.2.1 x0 hx0_ne
    let x := (N x0)⁻¹ • x0
    have hNx : N x = 1 := by
      rw [hN.2.2.2, abs_of_pos (inv_pos.mpr hNx0), inv_mul_cancel₀ hNx0.ne']
    have hgt' : Real.exp (r * ε * duration w) <
        N (V.induced hInv (Yword_mem_transferAlgebra w ε) x) := by
      have : N (V.induced hInv (Yword_mem_transferAlgebra w ε) x) =
          (N x0)⁻¹ * N (V.induced hInv (Yword_mem_transferAlgebra w ε) x0) := by
        simp [x, map_smul, hN.2.2.2, abs_of_pos (inv_pos.mpr hNx0)]
      rw [this, lt_inv_mul_iff₀ hNx0]
      linarith
    have hy_ne : V.induced hInv (Yword_mem_transferAlgebra w ε) x ≠ 0 := by
      intro h0; rw [h0, hN.1] at hgt'; linarith [Real.exp_pos (r * ε * duration w)]
    obtain ⟨plin, hplin, hpeq⟩ := exists_unitDual_supporting V hN hy_ne
    let p : V.Space →L[ℝ] ℝ := plin.toContinuousLinearMap
    refine ⟨ε, w, x, p, hε, hdur, hphys, hNx, hplin, ?_⟩
    change Real.exp (r * ε * duration w) < plin _
    rw [hpeq]; exact hgt'
  choose ε w x p hε hdur hphys hNx hp hgt using hseq
  let Uop : ℕ → V.Op := fun n => V.induced hInv (Yword_mem_transferAlgebra (w n) 0)
  let Wop : ℕ → V.Op := fun n => V.induced hInv (variation_mem_transferAlgebra (w n))
  let Dop : ℕ → V.Op := fun n => (duration (w n))⁻¹ • Wop n
  let Yop : ℕ → V.Op := fun n => V.induced hInv (Yword_mem_transferAlgebra (w n) (ε n))
  -- All sequences lie in compact closed balls in finite-dimensional normed spaces
  have hS_pos : ∀ n, 0 < duration (w n) := fun n => lt_of_lt_of_le (by positivity) (hdur n)
  have ht_pos : ∀ n, 0 < ε n * duration (w n) := fun n => mul_pos (hε n) (hS_pos n)
  have ht_lim : Tendsto (fun n => ε n * duration (w n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (ht_pos n).le) hphys
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hx_bdd : ∀ n, x n ∈ Metric.closedBall (0 : V.Space) C₁⁻¹ := fun n => by
    rw [Metric.mem_closedBall]; refine (dist_zero_right (x n)).trans_le ?_
    have h1 := (hequiv (x n)).1; rw [hNx n] at h1
    have h2 : ‖x n‖ ≤ C₁⁻¹ * 1 := (le_inv_mul_iff₀ hC₁).mpr (by simpa using h1)
    linarith
  have hp_bdd : ∀ n, p n ∈ Metric.closedBall (0 : V.Space →L[ℝ] ℝ) C₂ := fun n => by
    rw [Metric.mem_closedBall]; refine (dist_zero_right (p n)).trans_le ?_
    refine ContinuousLinearMap.opNorm_le_bound _ hC₂.le fun y => ?_
    calc ‖p n y‖ = |(p n).toLinearMap y| := Real.norm_eq_abs _
      _ ≤ N y := unitDual_le hN (hp n) y
      _ ≤ C₂ * ‖y‖ := (hequiv y).2
  have hU_mem : ∀ n, Uop n ∈ quotientFast K V := fun n =>
    subset_closure ⟨w n, Factor.induces_induced hInv _⟩
  have hD_bdd : ∀ n, Dop n ∈ Metric.closedBall (0 : V.Op) (K₀ ^ 2) := fun n => by
    rw [Metric.mem_closedBall]; refine (dist_zero_right (Dop n)).trans_le ?_
    simp only [Dop, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hS_pos n).le)]
    have hwn := (hexp (w n) 0).2.1
    calc (duration (w n))⁻¹ * ‖Wop n‖
        ≤ (duration (w n))⁻¹ * (K₀ ^ 2 * duration (w n)) :=
          mul_le_mul_of_nonneg_left hwn (inv_nonneg.mpr (hS_pos n).le)
      _ = K₀ ^ 2 := by field_simp [(hS_pos n).ne']
  have hc1 : IsCompact (Metric.closedBall (0 : V.Space) C₁⁻¹) := by
    have := FiniteDimensional.proper ℝ V.Space
    exact isCompact_closedBall _ _
  have hc2 : IsCompact (Metric.closedBall (0 : V.Space →L[ℝ] ℝ) C₂) := by
    have := FiniteDimensional.proper ℝ (V.Space →L[ℝ] ℝ)
    exact isCompact_closedBall _ _
  have hc3 : IsCompact (Metric.closedBall (0 : V.Op) (K₀ ^ 2)) := by
    have := Factor.factor_proper_op V
    exact isCompact_closedBall _ _
  obtain ⟨x₀, _, φ₁, hφ₁, hx₁⟩ := hc1.tendsto_subseq hx_bdd
  obtain ⟨p₀, _, φ₂, hφ₂, hp₂⟩ := hc2.tendsto_subseq (fun n => hp_bdd (φ₁ n))
  obtain ⟨U₀, _, φ₃, hφ₃, hU₃⟩ := (isCompact_quotientFast hB).tendsto_subseq (fun n => hU_mem (φ₁ (φ₂ n)))
  obtain ⟨D₀, _, φ₄, hφ₄, hD_lim⟩ := hc3.tendsto_subseq (fun n => hD_bdd (φ₁ (φ₂ (φ₃ n))))
  let φ : ℕ → ℕ := fun k => φ₁ (φ₂ (φ₃ (φ₄ k)))
  have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄))
  have hx_lim : Tendsto (fun k => x (φ k)) atTop (𝓝 x₀) :=
    hx₁.comp (hφ₂.comp (hφ₃.comp hφ₄)).tendsto_atTop
  have hp_lim : Tendsto (fun k => p (φ k)) atTop (𝓝 p₀) :=
    hp₂.comp (hφ₃.comp hφ₄).tendsto_atTop
  have hU_lim : Tendsto (fun k => Uop (φ k)) atTop (𝓝 U₀) :=
    hU₃.comp hφ₄.tendsto_atTop
  have hD_lim' : Tendsto (fun k => Dop (φ k)) atTop (𝓝 D₀) := hD_lim
  have happly_op : ∀ {f : ℕ → V.Op} {T₀ : V.Op} {y : ℕ → V.Space} {y₀ : V.Space},
      Tendsto f atTop (𝓝 T₀) → Tendsto y atTop (𝓝 y₀) →
      Tendsto (fun k => f k (y k)) atTop (𝓝 (T₀ y₀)) := fun {_ T₀ _ y₀} hf hy =>
    (isBoundedBilinearMap_apply.continuous.tendsto (T₀, y₀)).comp (hf.prodMk_nhds hy)
  have happly_dual : ∀ {f : ℕ → V.Space →L[ℝ] ℝ} {f₀ : V.Space →L[ℝ] ℝ} {y : ℕ → V.Space} {y₀ : V.Space},
      Tendsto f atTop (𝓝 f₀) → Tendsto y atTop (𝓝 y₀) →
      Tendsto (fun k => f k (y k)) atTop (𝓝 (f₀ y₀)) := fun {_ f₀ _ y₀} hf hy =>
    (isBoundedBilinearMap_apply.continuous.tendsto (f₀, y₀)).comp (hf.prodMk_nhds hy)
  have hpair_mem : (U₀, D₀) ∈ driftPairs K V := by
    refine ⟨fun k => w (φ k), fun k => Uop (φ k), fun k => Wop (φ k),
      fun k => ⟨hS_pos (φ k), Factor.induces_induced hInv _, Factor.induces_induced hInv _⟩,
      ?_, hU_lim.prodMk_nhds hD_lim'⟩
    have h1 : Tendsto (fun k => ((φ k + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    exact tendsto_atTop_mono (fun k => by simpa [Nat.cast_add, Nat.cast_one] using hdur (φ k)) h1
  -- N is continuous (Lipschitz with constant C₂)
  have hN_cont : Continuous N := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨C₂, hC₂.le⟩) fun y z => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    have h1 : N y - N z ≤ N (y - z) := by
      have := hN.2.2.1 (y - z) z; rw [sub_add_cancel] at this; linarith
    have h2 : N z - N y ≤ N (y - z) := by
      have := hN.2.2.1 (z - y) y; rw [sub_add_cancel] at this
      have hn : N (z - y) = N (y - z) := by
        rw [show z - y = (-1 : ℝ) • (y - z) by simp, hN.2.2.2]; simp
      linarith
    exact (abs_le.mpr ⟨by linarith, h1⟩).trans (hequiv (y - z)).2
  have hNx₀ : N x₀ = 1 :=
    tendsto_nhds_unique (hN_cont.tendsto x₀ |>.comp hx_lim)
      (by simpa [Function.comp_def, hNx] using (tendsto_const_nhds (x := (1 : ℝ)) (l := atTop)))
  -- p₀ has dual norm ≤ 1 on the N-unit ball
  have hp₀_le_one : ∀ r ∈ {r : ℝ | ∃ y, N y ≤ 1 ∧ r = |p₀ y|}, r ≤ 1 := by
    rintro _ ⟨y, hy, rfl⟩
    have hlim_y : Tendsto (fun k => |p (φ k) y|) atTop (𝓝 |p₀ y|) :=
      continuous_abs.tendsto _ |>.comp ((ContinuousLinearMap.apply ℝ ℝ y).continuous.tendsto p₀ |>.comp hp_lim)
    refine le_of_tendsto hlim_y (Eventually.of_forall fun k => ?_)
    exact (unitDual_le hN (hp (φ k)) y).trans hy
  -- p_k (Y_k x_k) → 1 and p_k (U_k x_k) → p₀ (U₀ x₀)
  have ht_sub : Tendsto (fun k => ε (φ k) * duration (w (φ k))) atTop (𝓝 0) :=
    ht_lim.comp hφ.tendsto_atTop
  have hdiff_YU : Tendsto (fun k => Yop (φ k) - Uop (φ k)) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (show Tendsto (fun k => K₀ ^ 2 * (ε (φ k) * duration (w (φ k))) *
          Real.exp (K₀ * (ε (φ k) * duration (w (φ k))))) atTop (𝓝 0) by
        have h1 : Tendsto (fun k => K₀ ^ 2 * (ε (φ k) * duration (w (φ k)))) atTop (𝓝 0) := by
          simpa using ht_sub.const_mul (K₀ ^ 2)
        have h2 : Tendsto (fun k => K₀ * (ε (φ k) * duration (w (φ k)))) atTop (𝓝 0) := by
          simpa using ht_sub.const_mul K₀
        have h3 : Tendsto (fun k => Real.exp (K₀ * (ε (φ k) * duration (w (φ k))))) atTop (𝓝 1) := by
          simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h2
        simpa using h1.mul h3)
    rw [sub_zero]
    have hbd := (hexp (w (φ k)) (ε (φ k))).2.2.1
    simpa [Yop, Uop, abs_of_pos (hε (φ k))] using hbd
  have hYU_apply : Tendsto (fun k => p (φ k) (Yop (φ k) (x (φ k))) - p (φ k) (Uop (φ k) (x (φ k))))
      atTop (𝓝 0) := by
    have hYlim : Tendsto (fun k => Yop (φ k)) atTop (𝓝 U₀) := by
      have := hdiff_YU.add hU_lim
      simpa using this
    have h1 := happly_dual hp_lim (happly_op hYlim hx_lim)
    have h2 := happly_dual hp_lim (happly_op hU_lim hx_lim)
    simpa using h1.sub h2
  have hpU_le : ∀ k, p (φ k) (Uop (φ k) (x (φ k))) ≤ 1 := fun k => by
    calc p (φ k) (Uop (φ k) (x (φ k)))
        ≤ |p (φ k) (Uop (φ k) (x (φ k)))| := le_abs_self _
      _ ≤ N (Uop (φ k) (x (φ k))) := unitDual_le hN (hp (φ k)) _
      _ ≤ N (x (φ k)) := hU_word (w (φ k)) (x (φ k))
      _ = 1 := hNx (φ k)
  have hpU_ge_lim : 1 ≤ p₀ (U₀ x₀) := by
    have hY_lim : Tendsto (fun k => p (φ k) (Yop (φ k) (x (φ k)))) atTop (𝓝 (p₀ (U₀ x₀))) := by
      have := hYU_apply.add (happly_dual hp_lim (happly_op hU_lim hx_lim))
      simpa using this
    have hexp_lim : Tendsto (fun k => Real.exp (r * (ε (φ k) * duration (w (φ k))))) atTop (𝓝 1) := by
      have h2 : Tendsto (fun k => r * (ε (φ k) * duration (w (φ k)))) atTop (𝓝 0) := by
        simpa using ht_sub.const_mul r
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h2
    refine le_of_tendsto_of_tendsto hexp_lim hY_lim (Eventually.of_forall fun k => ?_)
    have := (hgt (φ k)).le
    rwa [mul_assoc] at this
  have hpU_eq : p₀ (U₀ x₀) = 1 :=
    le_antisymm (le_of_tendsto (happly_dual hp_lim (happly_op hU_lim hx_lim))
      (Eventually.of_forall hpU_le)) hpU_ge_lim
  -- Cleanly close UnitDual's witness at U₀ x₀
  have hp₀_dual' : UnitDual V N p₀.toLinearMap := by
    refine ⟨⟨U₀ x₀, ?_, ?_⟩, hp₀_le_one⟩
    · have : Tendsto (fun k => N (Uop (φ k) (x (φ k)))) atTop (𝓝 (N (U₀ x₀))) :=
        hN_cont.tendsto _ |>.comp (happly_op hU_lim hx_lim)
      exact le_of_tendsto this (Eventually.of_forall fun k =>
        (hU_word (w (φ k)) (x (φ k))).trans_eq (hNx (φ k)))
    · change 1 = |p₀ (U₀ x₀)|; rw [hpU_eq, abs_one]
  -- Difference quotient yields r ≤ p₀ (D₀ x₀) ≤ b
  have hslope_le : ∀ k,
      (Real.exp (r * (ε (φ k) * duration (w (φ k)))) - 1) / (ε (φ k) * duration (w (φ k))) ≤
        p (φ k) (Dop (φ k) (x (φ k))) +
          C₂ * C₁⁻¹ * K₀ ^ 3 * (ε (φ k) * duration (w (φ k))) *
            Real.exp (K₀ * (ε (φ k) * duration (w (φ k)))) := by
    intro k
    have htk : 0 < ε (φ k) * duration (w (φ k)) := ht_pos (φ k)
    have h1 : Real.exp (r * (ε (φ k) * duration (w (φ k)))) - 1 ≤
        p (φ k) (Yop (φ k) (x (φ k))) - p (φ k) (Uop (φ k) (x (φ k))) := by
      have hg := hgt (φ k); rw [mul_assoc] at hg
      linarith [hpU_le k]
    have hdecomp : Yop (φ k) - Uop (φ k) =
        (ε (φ k) * duration (w (φ k))) • Dop (φ k) +
        (Yop (φ k) - Uop (φ k) - ε (φ k) • Wop (φ k)) := by
      simp only [Dop, smul_smul, mul_inv_cancel_right₀ (hS_pos (φ k)).ne']
      abel
    have hrem : p (φ k) ((Yop (φ k) - Uop (φ k) - ε (φ k) • Wop (φ k)) (x (φ k))) ≤
        C₂ * C₁⁻¹ * K₀ ^ 3 * (ε (φ k) * duration (w (φ k))) ^ 2 *
          Real.exp (K₀ * (ε (φ k) * duration (w (φ k)))) := by
      have hr_bd := (hexp (w (φ k)) (ε (φ k))).2.2.2
      simp only [abs_of_pos (hε (φ k))] at hr_bd
      have hxn : ‖x (φ k)‖ ≤ C₁⁻¹ := by
        have := hx_bdd (φ k); rw [Metric.mem_closedBall] at this
        exact (dist_zero_right (x (φ k))).symm.trans_le this
      calc _ ≤ |p (φ k) ((Yop (φ k) - Uop (φ k) - ε (φ k) • Wop (φ k)) (x (φ k)))| := le_abs_self _
        _ ≤ N ((Yop (φ k) - Uop (φ k) - ε (φ k) • Wop (φ k)) (x (φ k))) := unitDual_le hN (hp (φ k)) _
        _ ≤ C₂ * ‖(Yop (φ k) - Uop (φ k) - ε (φ k) • Wop (φ k)) (x (φ k))‖ := (hequiv _).2
        _ ≤ C₂ * (‖Yop (φ k) - Uop (φ k) - ε (φ k) • Wop (φ k)‖ * ‖x (φ k)‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ C₂ * ((K₀ ^ 3 * (ε (φ k) * duration (w (φ k))) ^ 2 *
              Real.exp (K₀ * (ε (φ k) * duration (w (φ k))))) * C₁⁻¹) := by gcongr
        _ = _ := by ring
    have h2 : p (φ k) (Yop (φ k) (x (φ k))) - p (φ k) (Uop (φ k) (x (φ k))) =
        (ε (φ k) * duration (w (φ k))) * p (φ k) (Dop (φ k) (x (φ k))) +
        p (φ k) ((Yop (φ k) - Uop (φ k) - ε (φ k) • Wop (φ k)) (x (φ k))) := by
      have := congrArg (fun T : V.Op => p (φ k) (T (x (φ k)))) hdecomp
      simpa [map_sub, map_add, map_smul, smul_eq_mul] using this
    rw [div_le_iff₀ htk]
    linarith [(by ring :
      (p (φ k) (Dop (φ k) (x (φ k))) + C₂ * C₁⁻¹ * K₀ ^ 3 * (ε (φ k) * duration (w (φ k))) *
        Real.exp (K₀ * (ε (φ k) * duration (w (φ k))))) * (ε (φ k) * duration (w (φ k))) =
      (ε (φ k) * duration (w (φ k))) * p (φ k) (Dop (φ k) (x (φ k))) +
      C₂ * C₁⁻¹ * K₀ ^ 3 * (ε (φ k) * duration (w (φ k))) ^ 2 *
        Real.exp (K₀ * (ε (φ k) * duration (w (φ k)))))]
  have hlhs_lim : Tendsto (fun k =>
      (Real.exp (r * (ε (φ k) * duration (w (φ k)))) - 1) / (ε (φ k) * duration (w (φ k))))
      atTop (𝓝 r) := by
    have hd : HasDerivAt (fun t : ℝ => Real.exp (r * t)) r 0 := by
      have := (Real.hasDerivAt_exp (r * 0)).comp 0 ((hasDerivAt_id 0).const_mul r)
      simpa [Function.comp_def] using this
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hd
    have hlim_sub : Tendsto (fun k => ε (φ k) * duration (w (φ k))) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_sub
        (Eventually.of_forall fun k => (ht_pos (φ k)).ne')
    simpa [slope_def_field, Function.comp_def, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc]
      using hs.comp hlim_sub
  have hrhs_lim : Tendsto (fun k =>
      p (φ k) (Dop (φ k) (x (φ k))) +
        C₂ * C₁⁻¹ * K₀ ^ 3 * (ε (φ k) * duration (w (φ k))) *
          Real.exp (K₀ * (ε (φ k) * duration (w (φ k)))))
      atTop (𝓝 (p₀ (D₀ x₀))) := by
    have h1 := happly_dual hp_lim (happly_op hD_lim' hx_lim)
    have h2 : Tendsto (fun k => C₂ * C₁⁻¹ * K₀ ^ 3 * (ε (φ k) * duration (w (φ k))) *
        Real.exp (K₀ * (ε (φ k) * duration (w (φ k))))) atTop (𝓝 0) := by
      have ha : Tendsto (fun k => C₂ * C₁⁻¹ * K₀ ^ 3 * (ε (φ k) * duration (w (φ k)))) atTop (𝓝 0) := by
        simpa using ht_sub.const_mul (C₂ * C₁⁻¹ * K₀ ^ 3)
      have hb : Tendsto (fun k => K₀ * (ε (φ k) * duration (w (φ k)))) atTop (𝓝 0) := by
        simpa using ht_sub.const_mul K₀
      have hc : Tendsto (fun k => Real.exp (K₀ * (ε (φ k) * duration (w (φ k))))) atTop (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hb
      simpa using ha.mul hc
    simpa using h1.add h2
  have hr_le : r ≤ p₀ (D₀ x₀) := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
    (Eventually.of_forall hslope_le)
  have hb_ge : p₀ (D₀ x₀) ≤ b := hD (U₀, D₀) hpair_mem x₀ p₀.toLinearMap hNx₀ hp₀_dual' hpU_eq
  linarith

/-- Single completed dwell bound for physical length `t = ε * s ≥ h / 2`. -/
lemma long_single_dwell_bound {K : Set (Mode d)} (hM : Model K) {V : Factor d}
    (hInv : Factor.Invariant K V) {b r' h : ℝ} (hbr' : b < r') (hsb : slowMax K ≤ (b : EReal))
    (hh : 0 < h) {N : V.Space → ℝ} (hN : IsNormOn V N)
    (hL : ∀ i ∈ K, ∀ t : ℝ, 0 ≤ t → ∃ T : V.Op, V.Induces (L i t) T ∧
      ∀ x, N (T x) ≤ Real.exp (b * t) * N x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ (a : K × Set.Ioi (0 : ℝ)), h / 2 ≤ ε * a.2.val →
      ∀ x : V.Space, N (V.induced hInv (Yword_mem_transferAlgebra [a] ε) x) ≤
        Real.exp (r' * ε * a.2.val) * N x := by
  let _ := Factor.factorNormedSpace V
  let _ : NormedRing V.Op := ContinuousLinearMap.toNormedRing
  let _ : NormedSpace ℝ V.Op := ContinuousLinearMap.toNormedSpace
  obtain ⟨C₁, C₂, hC₁, hC₂, hequiv⟩ := isNormOn_equiv_norm V hN
  obtain ⟨_, MR, _, _, hMR, _, _, hMR_bd, _⟩ := uniform_fast_constants hM
  let r'' := (b + r') / 2
  have hbr'' : b < r'' := by simp only [r'']; linarith
  have hr''r' : r'' < r' := by simp only [r'']; linarith
  have hr''_gt : slowMax K < (r'' : EReal) := lt_of_le_of_lt hsb (EReal.coe_lt_coe_iff.mpr hbr'')
  obtain ⟨Ce, δe, hCe, hδe, hexp_bd⟩ := single_dwell_exp_bound hM hr''_gt
  let H := max (h / 2) (Real.log ((C₂ / C₁) * MR * Ce + 1) / (r' - r'') + 1)
  have hgap : Real.exp ((r' - b) * (h / 2)) - 1 > 0 := by
    have : 0 < (r' - b) * (h / 2) := by positivity
    linarith [Real.add_one_le_exp ((r' - b) * (h / 2))]
  let η : ℝ := C₁ * (Real.exp ((r' - b) * (h / 2)) - 1) / (C₂ * MR * Real.exp (|b| * H) + 1)
  have hη : 0 < η := by positivity
  obtain ⟨δs, hδs, hslow⟩ := single_dwell_slow_limit hM (h := h / 2) (H := H) (by positivity) hη
  refine ⟨min δe δs, lt_min hδe hδs, fun ε hε0 hεδ a ha x => ?_⟩
  have hεe : ε < δe := hεδ.trans_le (min_le_left _ _)
  have hεs : ε < δs := hεδ.trans_le (min_le_right _ _)
  have hNnn : 0 ≤ N x := (mul_nonneg hC₁.le (norm_nonneg x)).trans (hequiv x).1
  let t := ε * a.2.val
  have ht0 : 0 ≤ t := by linarith
  by_cases hH : t ≤ H
  · -- Compact interval `[h/2, H]`: compare `Yword [a] ε` with `L a.1.val t`
    obtain ⟨TL, hTL, hTL_bd⟩ := hL a.1.val a.1.property t ht0
    have hdiff_mat : ‖Yword [a] ε - L a.1.val t‖ ≤ MR * η := by
      have h1 : Yword [a] ε - L a.1.val t =
          R a.1.val * (exp (t • physical ε a.1.val) - J a.1.val * exp (t • M a.1.val) * q a.1.val) := by
        rw [Yword_singleton_eq_phys hε0.ne', L]
        simp only [Matrix.mul_sub, Matrix.mul_assoc]
        rfl
      rw [h1]
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hMR_bd a.1.val a.1.property)
        (hslow ε hε0 hεs a.1.val a.1.property t ⟨ha, hH⟩).le (norm_nonneg _) (by positivity))
    have hdiff_op : ‖V.induced hInv (Yword_mem_transferAlgebra [a] ε) - TL‖ ≤ MR * η :=
      (Factor.norm_le_of_induces (Factor.induces_sub (Factor.induces_induced hInv _) hTL)).trans hdiff_mat
    have htri : N (V.induced hInv (Yword_mem_transferAlgebra [a] ε) x) ≤
        N (TL x) + N ((V.induced hInv (Yword_mem_transferAlgebra [a] ε) - TL) x) := by
      have := hN.2.2.1 (TL x) ((V.induced hInv (Yword_mem_transferAlgebra [a] ε) - TL) x)
      simpa [add_sub_cancel] using this
    have herr : N ((V.induced hInv (Yword_mem_transferAlgebra [a] ε) - TL) x) ≤
        (Real.exp ((r' - b) * (h / 2)) - 1) * Real.exp (b * t) * N x := by
      have hC1 : ‖x‖ ≤ C₁⁻¹ * N x := by
        have := (hequiv x).1; rwa [le_inv_mul_iff₀ hC₁]
      have hEb : Real.exp (-b * t) ≤ Real.exp (|b| * H) :=
        Real.exp_le_exp.mpr (mul_le_mul (neg_le_abs b) hH ht0 (abs_nonneg b))
      have hnum : C₂ * MR * η / C₁ ≤ (Real.exp ((r' - b) * (h / 2)) - 1) * Real.exp (b * t) := by
        have h1 : C₂ * MR * η / C₁ ≤
            (Real.exp ((r' - b) * (h / 2)) - 1) / Real.exp (|b| * H) := by
          simp only [η]
          rw [div_le_div_iff₀ hC₁ (Real.exp_pos _)]
          have : C₂ * MR * Real.exp (|b| * H) ≤ C₂ * MR * Real.exp (|b| * H) + 1 := by linarith
          field_simp [show C₂ * MR * Real.exp (|b| * H) + 1 ≠ 0 by positivity]
          have hpos : 0 ≤ C₁ * (Real.exp ((r' - b) * (h / 2)) - 1) := by positivity
          nlinarith
        refine h1.trans ?_
        have hinv : (Real.exp (|b| * H))⁻¹ ≤ Real.exp (b * t) := by
          rw [show Real.exp (b * t) = (Real.exp (-b * t))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
          exact inv_anti₀ (Real.exp_pos _) hEb
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv hgap.le
      calc N ((V.induced hInv (Yword_mem_transferAlgebra [a] ε) - TL) x)
          ≤ C₂ * ‖(V.induced hInv (Yword_mem_transferAlgebra [a] ε) - TL) x‖ := (hequiv _).2
        _ ≤ C₂ * (‖V.induced hInv (Yword_mem_transferAlgebra [a] ε) - TL‖ * ‖x‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ C₂ * ((MR * η) * (C₁⁻¹ * N x)) := by gcongr
        _ = (C₂ * MR * η / C₁) * N x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hnum hNnn
    have hexp_mono : Real.exp ((r' - b) * (h / 2)) ≤ Real.exp ((r' - b) * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc N (V.induced hInv (Yword_mem_transferAlgebra [a] ε) x)
        ≤ Real.exp (b * t) * N x + (Real.exp ((r' - b) * (h / 2)) - 1) * Real.exp (b * t) * N x := by
          linarith [hTL_bd x]
      _ = Real.exp ((r' - b) * (h / 2)) * Real.exp (b * t) * N x := by ring
      _ ≤ Real.exp ((r' - b) * t) * Real.exp (b * t) * N x := by gcongr
      _ = Real.exp (r' * ε * a.2.val) * N x := by rw [← Real.exp_add]; congr 2; simp only [t]; ring
  · -- Tail `t > H`: use `single_dwell_exp_bound` at rate `r'' < r'`
    push Not at hH
    have hmat : ‖Yword [a] ε‖ ≤ MR * Ce * Real.exp (r'' * t) := by
      rw [Yword_singleton_eq_phys hε0.ne']
      exact (Matrix.l2_opNorm_mul _ _).trans (by
        calc ‖R a.1.val‖ * ‖exp (t • physical ε a.1.val)‖
            ≤ MR * (Ce * Real.exp (r'' * t)) :=
              mul_le_mul (hMR_bd a.1.val a.1.property)
                (hexp_bd ε hε0 hεe a.1.val a.1.property t ht0) (norm_nonneg _) (by positivity)
          _ = MR * Ce * Real.exp (r'' * t) := by ring)
    have hC_abs : (C₂ / C₁) * MR * Ce ≤ Real.exp ((r' - r'') * t) := by
      have hpos : 0 < r' - r'' := sub_pos.mpr hr''r'
      have hlt : Real.log ((C₂ / C₁) * MR * Ce + 1) < (r' - r'') * t := by
        have h1 : Real.log ((C₂ / C₁) * MR * Ce + 1) / (r' - r'') + 1 < t :=
          lt_of_le_of_lt (le_max_right _ _) hH
        have h2 := mul_lt_mul_of_pos_left h1 hpos
        rw [mul_add, mul_div_cancel₀ _ hpos.ne', mul_one] at h2
        linarith
      have he := Real.exp_lt_exp.mpr hlt
      rw [Real.exp_log (by positivity)] at he
      linarith
    have hC1 : ‖x‖ ≤ C₁⁻¹ * N x := by
      have := (hequiv x).1; rwa [le_inv_mul_iff₀ hC₁]
    calc N (V.induced hInv (Yword_mem_transferAlgebra [a] ε) x)
        ≤ C₂ * ‖V.induced hInv (Yword_mem_transferAlgebra [a] ε) x‖ := (hequiv _).2
      _ ≤ C₂ * (‖V.induced hInv (Yword_mem_transferAlgebra [a] ε)‖ * ‖x‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ C₂ * ((MR * Ce * Real.exp (r'' * t)) * (C₁⁻¹ * N x)) := by
          gcongr; exact (Factor.norm_le_of_induces (Factor.induces_induced hInv _)).trans hmat
      _ = ((C₂ / C₁) * MR * Ce) * Real.exp (r'' * t) * N x := by ring
      _ ≤ Real.exp ((r' - r'') * t) * Real.exp (r'' * t) * N x := by gcongr
      _ = Real.exp (r' * ε * a.2.val) * N x := by rw [← Real.exp_add]; congr 2; simp only [t]; ring

/-- Split a word into a prefix whose total duration reaches `T > 0` with minimal length. -/
private lemma split_first_reach {T : ℝ} (hT : 0 < T) (u : Word K) (hreach : T ≤ duration u) :
    ∃ (pre : Word K) (a : K × Set.Ioi (0 : ℝ)) (rest : Word K),
      u = pre ++ [a] ++ rest ∧ duration pre < T ∧ T ≤ duration (pre ++ [a]) := by
  induction u generalizing T with
  | nil =>
    simp [duration] at hreach; linarith
  | cons b tl ih =>
    by_cases hb : T ≤ b.2.val
    · exact ⟨[], b, tl, by simp, by simpa using hT, by simpa using hb⟩
    · push Not at hb
      have hrem : T - b.2.val ≤ duration tl := by simp [duration_cons] at hreach; linarith
      obtain ⟨pre, a, rest, heq, hpre_lt, hge⟩ := ih (by linarith) hrem
      refine ⟨b :: pre, a, rest, by simp [heq],
        by simp [duration_cons]; linarith,
        by simp [duration_cons, duration_append] at hge ⊢; linarith⟩

/-- Equation (4.6): for any `r > contactRate K V`, uniform exponential upper bound on all
completed words on `V`. -/
lemma upper_word_bound {K : Set (Mode d)} (hM : Model K) {V : Factor d}
    (hInv : Factor.Invariant K V) (hB : Bounded (quotientFast K V))
    {r : ℝ} (hr : contactRate K V < (r : EReal)) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ w : Word K, ∃ T : V.Op, V.Induces (Yword w ε) T ∧
        ‖T‖ ≤ c * Real.exp (r * ε * duration w) := by
  let _ := Factor.factorNormedSpace V
  let _ : NormedRing V.Op := ContinuousLinearMap.toNormedRing
  let _ : NormedSpace ℝ V.Op := ContinuousLinearMap.toNormedSpace
  have hex : ∃ b : ℝ, Admissible K V b ∧ b < r := by
    by_contra! h
    have hle : (r : EReal) ≤ contactRate K V :=
      le_iInf fun b => le_iInf fun hb => EReal.coe_le_coe_iff.mpr (h b hb)
    exact not_lt_of_ge hle hr
  obtain ⟨b, ⟨hsb, N, hN, hU, hL, hD⟩, hbr⟩ := hex
  let r' := (b + r) / 2
  have hbr' : b < r' := by simp only [r']; linarith
  have hr'r : r' < r := by simp only [r']; linarith
  obtain ⟨C₁, C₂, hC₁, hC₂, hequiv⟩ := isNormOn_equiv_norm V hN
  obtain ⟨K₀, hK₀, hexp⟩ := lemma_expand_word hM hInv hB
  obtain ⟨S₀, h, hS₀, hh, hshort⟩ := short_word_bound hM hInv hB hbr hN hU hD
  obtain ⟨δ₁, hδ₁, hlong⟩ := long_single_dwell_bound hM hInv hbr' hsb hh hN hL
  -- N-nonexpansiveness of unperturbed words
  have hU_word : ∀ w : Word K, ∀ x : V.Space,
      N (V.induced hInv (Yword_mem_transferAlgebra w 0) x) ≤ N x := by
    intro w
    induction w with
    | nil =>
      intro x
      have h1 : V.induced hInv (Yword_mem_transferAlgebra [] 0) = 1 :=
        Factor.induces_unique (Factor.induces_induced hInv _)
          (by simpa [Yword] using Factor.induces_one)
      rw [h1]; exact le_rfl
    | cons a rest ih =>
      intro x
      obtain ⟨Ta, hTa, hTa_ne⟩ := hU a.1.val a.1.property a.2.val a.2.property.le
      have heq : V.induced hInv (Yword_mem_transferAlgebra (a :: rest) 0) =
          V.induced hInv (Yword_mem_transferAlgebra rest 0) * Ta :=
        Factor.induces_unique (Factor.induces_induced hInv _) (by
          rw [Yword, product_cons]
          exact Factor.induces_mul (Factor.induces_induced hInv _) (by simpa [U] using hTa))
      rw [heq]; exact (ih (Ta x)).trans (hTa_ne x)
  let C_v : ℝ := (C₂ / C₁) * K₀ ^ 2 * Real.exp (K₀ * h)
  let C_tail : ℝ := (C₂ / C₁) * K₀ * Real.exp ((K₀ + |r|) * h)
  have hC_tail_1 : 1 ≤ C_tail := by
    have : 1 ≤ K₀ := hK₀
    have h1 : 1 ≤ Real.exp ((K₀ + |r|) * h) := Real.one_le_exp (by positivity)
    have h2 : C₁ ≤ C₂ := by
      have := nontrivial_factor_space V
      obtain ⟨y, hy⟩ := exists_ne (0 : V.Space)
      have ⟨h1, h2⟩ := hequiv y
      have hnp : 0 < ‖y‖ := norm_pos_iff.mpr hy
      nlinarith
    have h3 : 1 ≤ C₂ / C₁ := (one_le_div hC₁).mpr h2
    have h4 : 1 ≤ (C₂ / C₁) * K₀ := one_le_mul_of_one_le_of_one_le h3 hK₀
    exact one_le_mul_of_one_le_of_one_le h4 h1
  let δ : ℝ := min δ₁ (min (h / (2 * S₀)) ((r - r') * (h / 2) / ((C_v + |r|) * S₀ + 1)))
  have hδpos : 0 < δ := by positivity
  -- Strong induction on word length for the N-norm bound
  have hN_bound : ∀ ε : ℝ, 0 < ε → ε < δ → ∀ (n : ℕ) (w : Word K), w.length ≤ n →
      ∀ x : V.Space, N (V.induced hInv (Yword_mem_transferAlgebra w ε) x) ≤
        C_tail * Real.exp (r * ε * duration w) * N x := by
    intro ε hε0 hεδ
    have hε1 : ε < δ₁ := hεδ.trans_le (min_le_left _ _)
    have hεS0 : ε * S₀ ≤ h / 2 := by
      have h1 : ε < h / (2 * S₀) := hεδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := mul_lt_mul_of_pos_right h1 hS₀
      rw [show h / (2 * S₀) * S₀ = h / 2 by field_simp [hS₀.ne']] at h2
      exact h2.le
    have hε_sl : (C_v + |r|) * (ε * S₀) ≤ (r - r') * (h / 2) := by
      have h1 : ε < (r - r') * (h / 2) / ((C_v + |r|) * S₀ + 1) :=
        hεδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := mul_lt_mul_of_pos_right h1 (by positivity : 0 < (C_v + |r|) * S₀ + 1)
      rw [div_mul_cancel₀ _ (by positivity)] at h2
      nlinarith
    intro n
    induction n with
    | zero =>
      intro w hlen x
      rw [Nat.le_zero, List.length_eq_zero_iff] at hlen
      subst hlen
      have h1 : V.induced hInv (Yword_mem_transferAlgebra [] ε) = 1 :=
        Factor.induces_unique (Factor.induces_induced hInv _)
          (by simpa [Yword] using Factor.induces_one)
      rw [h1, duration_nil, mul_zero, Real.exp_zero, mul_one]
      have hNnn : 0 ≤ N x := (mul_nonneg hC₁.le (norm_nonneg x)).trans (hequiv x).1
      change N x ≤ C_tail * N x
      nlinarith
    | succ n ih =>
      intro w hlen x
      have hNnn : 0 ≤ N x := (mul_nonneg hC₁.le (norm_nonneg x)).trans (hequiv x).1
      by_cases hdur : duration w < S₀
      · -- Remainder word of fast length `< S₀`
        have ht_le : ε * duration w ≤ h := by nlinarith [hdur, duration_nonneg w]
        have hY_n : ‖V.induced hInv (Yword_mem_transferAlgebra w ε)‖ ≤ K₀ * Real.exp (K₀ * h) := by
          have := (hexp w ε).1
          simp only [abs_of_pos hε0] at this
          exact this.trans (by gcongr)
        have hC1 : ‖x‖ ≤ C₁⁻¹ * N x := by
          have := (hequiv x).1; rwa [le_inv_mul_iff₀ hC₁]
        have hexp_r : 1 ≤ Real.exp (|r| * h) * Real.exp (r * ε * duration w) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by
            have h0 : 0 ≤ ε * duration w := mul_nonneg hε0.le (duration_nonneg w)
            have : -|r| * (ε * duration w) ≤ r * (ε * duration w) :=
              mul_le_mul_of_nonneg_right (neg_abs_le r) h0
            have : |r| * (ε * duration w) ≤ |r| * h := mul_le_mul_of_nonneg_left ht_le (abs_nonneg r)
            linarith)
        calc N (V.induced hInv (Yword_mem_transferAlgebra w ε) x)
            ≤ C₂ * ‖V.induced hInv (Yword_mem_transferAlgebra w ε) x‖ := (hequiv _).2
          _ ≤ C₂ * (‖V.induced hInv (Yword_mem_transferAlgebra w ε)‖ * ‖x‖) := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ C₂ * ((K₀ * Real.exp (K₀ * h)) * (C₁⁻¹ * N x)) := by gcongr
          _ = ((C₂ / C₁) * K₀ * Real.exp (K₀ * h)) * 1 * N x := by ring
          _ ≤ ((C₂ / C₁) * K₀ * Real.exp (K₀ * h)) * (Real.exp (|r| * h) * Real.exp (r * ε * duration w)) * N x := by
              gcongr
          _ = C_tail * Real.exp (r * ε * duration w) * N x := by
              simp only [C_tail, add_mul, Real.exp_add]; ring
      · -- Split first prefix reaching `S₀`
        push Not at hdur
        obtain ⟨pre, a, rest, hw_eq, hpre_lt, hge⟩ := split_first_reach hS₀ w hdur
        have hlen_rest : rest.length ≤ n := by
          have := congrArg List.length hw_eq
          simp only [List.length_append, List.length_singleton] at this
          omega
        let blk := pre ++ [a]
        have hmul_w : V.induced hInv (Yword_mem_transferAlgebra w ε) =
            V.induced hInv (Yword_mem_transferAlgebra rest ε) *
            V.induced hInv (Yword_mem_transferAlgebra blk ε) :=
          Factor.induces_unique (Factor.induces_induced hInv _) (by
            rw [hw_eq, Yword, product_append]
            exact Factor.induces_mul (Factor.induces_induced hInv _) (Factor.induces_induced hInv _))
        have hblk_bd : N (V.induced hInv (Yword_mem_transferAlgebra blk ε) x) ≤
            Real.exp (r * ε * duration blk) * N x := by
          by_cases hph : ε * duration blk ≤ h
          · exact hshort ε hε0 blk hge hph x
          · push Not at hph
            let v := ε * duration pre
            let u := ε * a.2.val
            have hv_le : v ≤ h / 2 := by
              have : v < ε * S₀ := mul_lt_mul_of_pos_left hpre_lt hε0
              linarith
            have hu_ge : h / 2 ≤ u := by
              have hsum : duration blk = duration pre + a.2.val := by simp [blk, duration_append]
              rw [hsum, mul_add] at hph
              linarith
            have hmul_blk : V.induced hInv (Yword_mem_transferAlgebra blk ε) =
                V.induced hInv (Yword_mem_transferAlgebra [a] ε) *
                V.induced hInv (Yword_mem_transferAlgebra pre ε) :=
              Factor.induces_unique (Factor.induces_induced hInv _) (by
                simp only [blk, Yword, product_append]
                exact Factor.induces_mul (Factor.induces_induced hInv _) (Factor.induces_induced hInv _))
            have hpre_bd : N (V.induced hInv (Yword_mem_transferAlgebra pre ε) x) ≤
                (1 + C_v * v) * N x := by
              have htri : N (V.induced hInv (Yword_mem_transferAlgebra pre ε) x) ≤
                  N (V.induced hInv (Yword_mem_transferAlgebra pre 0) x) +
                  N ((V.induced hInv (Yword_mem_transferAlgebra pre ε) -
                    V.induced hInv (Yword_mem_transferAlgebra pre 0)) x) := by
                have := hN.2.2.1 (V.induced hInv (Yword_mem_transferAlgebra pre 0) x)
                  ((V.induced hInv (Yword_mem_transferAlgebra pre ε) -
                    V.induced hInv (Yword_mem_transferAlgebra pre 0)) x)
                simpa [add_sub_cancel] using this
              have hdiff := (hexp pre ε).2.2.1
              simp only [abs_of_pos hε0] at hdiff
              have hC1 : ‖x‖ ≤ C₁⁻¹ * N x := by
                have := (hequiv x).1; rwa [le_inv_mul_iff₀ hC₁]
              have hdiffN : N ((V.induced hInv (Yword_mem_transferAlgebra pre ε) -
                  V.induced hInv (Yword_mem_transferAlgebra pre 0)) x) ≤ C_v * v * N x := by
                have hv_nn : 0 ≤ v := mul_nonneg hε0.le (duration_nonneg pre)
                have hK0_nn : 0 ≤ K₀ := by linarith
                calc _ ≤ C₂ * ‖(V.induced hInv (Yword_mem_transferAlgebra pre ε) -
                        V.induced hInv (Yword_mem_transferAlgebra pre 0)) x‖ := (hequiv _).2
                  _ ≤ C₂ * (‖V.induced hInv (Yword_mem_transferAlgebra pre ε) -
                        V.induced hInv (Yword_mem_transferAlgebra pre 0)‖ * ‖x‖) := by
                      gcongr; exact ContinuousLinearMap.le_opNorm _ _
                  _ ≤ C₂ * ((K₀ ^ 2 * v * Real.exp (K₀ * v)) * (C₁⁻¹ * N x)) := by gcongr
                  _ ≤ C₂ * ((K₀ ^ 2 * v * Real.exp (K₀ * h)) * (C₁⁻¹ * N x)) := by
                      gcongr; linarith
                  _ = C_v * v * N x := by simp only [C_v]; ring
              linarith [hU_word pre x]
            have hscalar : (1 + C_v * v) * Real.exp (r' * u) ≤ Real.exp (r * (u + v)) := by
              have hv_nn : 0 ≤ v := mul_nonneg hε0.le (duration_nonneg pre)
              have h1 : 1 + C_v * v ≤ Real.exp (C_v * v) := by linarith [Real.add_one_le_exp (C_v * v)]
              have h2 : C_v * v + r' * u ≤ r * (u + v) := by
                have hv_lt : v ≤ ε * S₀ := mul_le_mul_of_nonneg_left hpre_lt.le hε0.le
                have hrv : -r * v ≤ |r| * v := by nlinarith [neg_abs_le r, hv_nn]
                have hrr : (r - r') * (h / 2) ≤ (r - r') * u := by nlinarith
                have := mul_le_mul_of_nonneg_left hv_lt (by positivity : 0 ≤ C_v + |r|)
                linarith
              calc (1 + C_v * v) * Real.exp (r' * u)
                  ≤ Real.exp (C_v * v) * Real.exp (r' * u) := by gcongr
                _ = Real.exp (C_v * v + r' * u) := (Real.exp_add _ _).symm
                _ ≤ Real.exp (r * (u + v)) := Real.exp_le_exp.mpr h2
            rw [hmul_blk]
            have hsum : r * ε * duration blk = r * (u + v) := by
              simp only [blk, duration_append, duration_cons, duration_nil, add_zero, u, v]; ring
            rw [hsum]
            calc N (V.induced hInv (Yword_mem_transferAlgebra [a] ε)
                    (V.induced hInv (Yword_mem_transferAlgebra pre ε) x))
                ≤ Real.exp (r' * ε * a.2.val) * N (V.induced hInv (Yword_mem_transferAlgebra pre ε) x) :=
                  hlong ε hε0 hε1 a hu_ge _
              _ ≤ Real.exp (r' * u) * ((1 + C_v * v) * N x) := by
                  rw [show r' * ε * a.2.val = r' * u by simp only [u]; ring]
                  gcongr
              _ = ((1 + C_v * v) * Real.exp (r' * u)) * N x := by ring
              _ ≤ Real.exp (r * (u + v)) * N x := mul_le_mul_of_nonneg_right hscalar hNnn
        rw [hmul_w]
        calc N (V.induced hInv (Yword_mem_transferAlgebra rest ε)
                (V.induced hInv (Yword_mem_transferAlgebra blk ε) x))
            ≤ C_tail * Real.exp (r * ε * duration rest) *
                N (V.induced hInv (Yword_mem_transferAlgebra blk ε) x) :=
              ih rest hlen_rest _
          _ ≤ C_tail * Real.exp (r * ε * duration rest) *
                (Real.exp (r * ε * duration blk) * N x) := by gcongr
          _ = C_tail * Real.exp (r * ε * duration w) * N x := by
              have hd_eq : duration w = duration blk + duration rest := by
                rw [hw_eq, duration_append]
              rw [hd_eq]
              have : r * ε * duration rest + r * ε * duration blk = r * ε * (duration blk + duration rest) := by ring
              calc _ = C_tail * (Real.exp (r * ε * duration rest) * Real.exp (r * ε * duration blk)) * N x := by ring
                _ = _ := by rw [← Real.exp_add, this]
  refine ⟨(C₂ / C₁) * C_tail, δ, by positivity, hδpos, fun ε hε0 hεδ w => ?_⟩
  refine ⟨V.induced hInv (Yword_mem_transferAlgebra w ε), Factor.induces_induced hInv _, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  calc ‖V.induced hInv (Yword_mem_transferAlgebra w ε) x‖
      ≤ C₁⁻¹ * N (V.induced hInv (Yword_mem_transferAlgebra w ε) x) := by
        have := (hequiv (V.induced hInv (Yword_mem_transferAlgebra w ε) x)).1
        rwa [le_inv_mul_iff₀ hC₁]
    _ ≤ C₁⁻¹ * (C_tail * Real.exp (r * ε * duration w) * N x) := by
        gcongr; exact hN_bound ε hε0 hεδ w.length w le_rfl x
    _ ≤ C₁⁻¹ * (C_tail * Real.exp (r * ε * duration w) * (C₂ * ‖x‖)) := by
        gcongr; exact (hequiv x).2
    _ = (C₂ / C₁) * C_tail * Real.exp (r * ε * duration w) * ‖x‖ := by ring

end ImpulsiveProof

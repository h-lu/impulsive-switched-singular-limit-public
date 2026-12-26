module
public import Bounded13.ProofStatement
public import Contact43.Sliding

/-!
# Part A of Theorem 1.3 and `tilde K ≤ contactRate K (whole hd)`

Proves:
1. `tilde_le_contactRate_whole`: under `Model K` and `Bounded (fastSet K)`, pulls any admissible
   norm `N` on `whole hd` back to `State d`, yielding `tilde K ≤ contactRate K (whole hd)`.
2. `theorem_1_3_partA`: under `Model K` and `Bounded (fastSet K)`, the physical exponent
   converges to a finite `l : ℝ` with `slowMax K ≤ bar K ≤ tilde K ≤ l` and `UniformBound K r`
   for every `r > l`; conversely, `UniformBound K r` for any real `r` implies `Bounded (fastSet K)`.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace ImpulsiveProof

variable {d : ℕ} {K : Set (Mode d)}

/-- Uniform bounds on `‖J i‖` and `‖q i‖` over compact `K` under `Model K`. -/
lemma uniform_Jq_bound (hM : Model K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i ∈ K, ‖J i‖ ≤ B ∧ ‖q i‖ ≤ B := by
  have hstr : ∀ ℓ : Fin (d + 1), ∃ B : ℝ, 0 ≤ B ∧ ∀ i ∈ stratum K ℓ,
      ‖JF ℓ i‖ ≤ B ∧ ‖qF ℓ i‖ ≤ B := by
    intro ℓ
    have hc := isCompact_stratum hM.2.2.1 ℓ
    obtain ⟨RJ, hRJ⟩ := (hc.image_of_continuousOn (continuousOn_JF hM ℓ)).isBounded.subset_closedBall (0 : Rect d ℓ.val)
    obtain ⟨Rq, hRq⟩ := (hc.image_of_continuousOn (continuousOn_qF ℓ)).isBounded.subset_closedBall (0 : Rect ℓ.val d)
    refine ⟨max (max RJ Rq) 0, le_max_right _ _, fun i hi => ?_⟩
    have h1 := hRJ ⟨i, hi, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 := hRq ⟨i, hi, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at h2
    exact ⟨h1.trans ((le_max_left _ _).trans (le_max_left _ _)),
           h2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  choose Bℓ hBℓ hBℓ_bd using hstr
  refine ⟨1 + ∑ ℓ : Fin (d + 1), Bℓ ℓ,
    by linarith [Finset.sum_nonneg (s := Finset.univ) fun ℓ _ => hBℓ ℓ],
    fun i hi => ?_⟩
  have hle := Finset.single_le_sum (fun ℓ _ => hBℓ ℓ) (Finset.mem_univ i.1)
  have ⟨h1, h2⟩ := hBℓ_bd i.1 i ⟨hi, rfl⟩
  exact ⟨by change ‖JF i.1 i‖ ≤ _; linarith, by change ‖qF i.1 i‖ ≤ _; linarith⟩

/-- Uniform bound on `‖exp (u • M j)‖` for `u ≥ 0` and `j ∈ K` at any rate `c > slowMax K`. -/
lemma uniform_slow_exp_bound (hM : Model K) {c : ℝ} (hc : slowMax K < (c : EReal)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j ∈ K, ∀ u : ℝ, 0 ≤ u → ‖exp (u • M j)‖ ≤ C * Real.exp (c * u) := by
  have hstr : ∀ ℓ : Fin (d + 1), ∃ C : ℝ, 0 ≤ C ∧ ∀ j ∈ stratum K ℓ, ∀ u : ℝ, 0 ≤ u →
      ‖exp (u • MF ℓ j)‖ ≤ C * Real.exp (c * u) := by
    intro ℓ
    by_cases hne : (stratum K ℓ).Nonempty
    · obtain ⟨j₀, hj₀⟩ := hne
      have hℓ_pos : 1 ≤ ℓ.val := by
        have := (hM.2.2.2 j₀ hj₀.1).1; simpa [ell, hj₀.2] using this
      let : NeZero ℓ.val := ⟨by omega⟩
      have hspec : ∀ j ∈ stratum K ℓ, ∀ z ∈ eigenvalues (MF ℓ j), z.re < c := by
        intro j hj z hz
        have hle : (z.re : EReal) ≤ slowMax K :=
          le_iSup_of_le ⟨j, hj.1⟩ (le_iSup_of_le ⟨z, by
            have : eigenvalues (MF ℓ j) = eigenvalues (M j) := by
              rcases j with ⟨ℓ', rest⟩; have h' : ℓ' = ℓ := hj.2; subst h'; rfl
            rwa [← this]⟩ le_rfl)
        exact EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hle hc)
      obtain ⟨C, hC, hbd⟩ := uniform_exp_bound_of_compact (isCompact_stratum hM.2.2.1 ℓ)
        (continuousOn_MF hM ℓ) hspec
      exact ⟨C, hC.le, hbd⟩
    · exact ⟨0, le_rfl, fun j hj => (hne ⟨j, hj⟩).elim⟩
  choose Cℓ hCℓ hCℓ_bd using hstr
  refine ⟨1 + ∑ ℓ : Fin (d + 1), Cℓ ℓ,
    by linarith [Finset.sum_nonneg (s := Finset.univ) fun ℓ _ => hCℓ ℓ],
    fun j hj u hu => ?_⟩
  have hle := Finset.single_le_sum (fun ℓ _ => hCℓ ℓ) (Finset.mem_univ j.1)
  have hb := hCℓ_bd j.1 j ⟨hj, rfl⟩ u hu
  change ‖exp (u • MF j.1 j)‖ ≤ _
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-- Direct proof of `tilde K ≤ contactRate K (whole hM.1)` by pulling an admissible norm
back from `(whole hM.1).Space` to `State d`. -/
lemma tilde_le_contactRate_whole (hM : Model K) (hB : Bounded (fastSet K)) :
    tilde K ≤ contactRate K (whole hM.1) := by
  have hlt_top : contactRate K (whole hM.1) < ⊤ :=
    contactRate_lt_top hM (whole_invariant (K := K) hM.1) (whole_bounded_quotientFast hM.1 hB)
  have hge_a : slowMax K ≤ contactRate K (whole hM.1) := slowMax_le_contactRate (whole hM.1)
  obtain ⟨a, _, _, ha_eq, _, _, _⟩ := slowMax_eq_coe_and_attained hM
  have hne_bot : contactRate K (whole hM.1) ≠ ⊥ := by
    intro h; rw [h, ha_eq] at hge_a; exact absurd hge_a (by simp)
  suffices hmain : ∀ b : ℝ, contactRate K (whole hM.1) < (b : EReal) → tilde K ≤ (b : EReal) by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    cases c with
    | bot => exact absurd hc (by simp [hne_bot])
    | top => exact le_top
    | coe b => exact hmain b hc
  intro b hb
  have hex : ∃ b' : ℝ, Admissible K (whole hM.1) b' ∧ b' < b := by
    by_contra! h
    have hle : (b : EReal) ≤ contactRate K (whole hM.1) :=
      le_iInf fun b' => le_iInf fun hb' => EReal.coe_le_coe_iff.mpr (h b' hb')
    exact not_lt_of_ge hle hb
  obtain ⟨b', ⟨hsb', N, hN, hU, hL, _⟩, hb'b⟩ := hex
  let V := whole hM.1
  let mk : State d → V.Space := fun x => V.lower.mkQ ⟨x, trivial⟩
  let N₀ : State d → ℝ := fun x => N (mk x)
  obtain ⟨C₁, C₂, hC₁, hC₂, hequiv⟩ := isNormOn_equiv_norm V hN
  have hmk_norm : ∀ x : State d, ‖mk x‖ = ‖x‖ := fun x => by
    change ‖(QuotientAddGroup.mk (s := V.lower.toAddSubgroup) ⟨x, trivial⟩ : V.Space)‖ = ‖x‖
    rw [QuotientAddGroup.norm_mk]
    have hbot : (V.lower.toAddSubgroup : Set V.Y) = {0} := by
      ext u; constructor
      · intro hu; exact Subtype.ext hu
      · rintro rfl; exact V.lower.zero_mem
    rw [hbot, Metric.infDist_singleton, dist_zero_right]; rfl
  have hequiv₀ : ∀ x : State d, C₁ * ‖x‖ ≤ N₀ x ∧ N₀ x ≤ C₂ * ‖x‖ := fun x => by
    simpa [N₀, hmk_norm x] using hequiv (mk x)
  have hN₀_nn : ∀ x : State d, 0 ≤ N₀ x := fun x => (mul_nonneg hC₁.le (norm_nonneg x)).trans (hequiv₀ x).1
  have hN₀_cont : Continuous N₀ := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨C₂, hC₂.le⟩) fun x y => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    have h1 : N₀ x - N₀ y ≤ N₀ (x - y) := by
      have := hN.2.2.1 (mk (x - y)) (mk y)
      have he : mk (x - y) + mk y = mk x := by
        change V.lower.mkQ ⟨x - y, trivial⟩ + V.lower.mkQ ⟨y, trivial⟩ = V.lower.mkQ ⟨x, trivial⟩
        rw [← map_add]; congr 1; ext; simp
      rw [he] at this
      linarith
    have h2 : N₀ y - N₀ x ≤ N₀ (x - y) := by
      have := hN.2.2.1 (mk (y - x)) (mk x)
      have he : mk (y - x) + mk x = mk y := by
        change V.lower.mkQ ⟨y - x, trivial⟩ + V.lower.mkQ ⟨x, trivial⟩ = V.lower.mkQ ⟨y, trivial⟩
        rw [← map_add]; congr 1; ext; simp
      rw [he] at this
      have hn : N₀ (y - x) = N₀ (x - y) := by
        have : mk (y - x) = (-1 : ℝ) • mk (x - y) := by
          change V.lower.mkQ ⟨y - x, trivial⟩ = (-1 : ℝ) • V.lower.mkQ ⟨x - y, trivial⟩
          rw [← map_smul]; congr 1; ext; simp
        change N (mk (y - x)) = N (mk (x - y))
        rw [this, hN.2.2.2]; simp
      linarith
    exact (abs_le.mpr ⟨by linarith, h1⟩).trans (hequiv₀ (x - y)).2
  -- Helper: if `V.Induces X T`, then `T (mk x) = mk (toCLM X x)`
  have hind_mk : ∀ {X : Mat d} {T : V.Op}, V.Induces X T →
      ∀ x : State d, T (mk x) = mk (toCLM X x) := fun {X T} hT x => by
    obtain ⟨z, hz, hqz⟩ := hT ⟨x, trivial⟩
    have hz' : z = ⟨toCLM X x, trivial⟩ := Subtype.ext hz
    rw [← hqz, hz']
  -- All `W ∈ fastSet K` are `N₀`-nonexpansive
  have hW_ne : ∀ W ∈ fastSet K, ∀ x : State d, N₀ (toCLM W x) ≤ N₀ x := by
    let S_ne : Set (Mat d) := {W | ∀ x : State d, N₀ (toCLM W x) ≤ N₀ x}
    have hS_closed : IsClosed S_ne := by
      have heq : S_ne = ⋂ x : State d, {W : Mat d | N₀ (toCLM W x) ≤ N₀ x} := by
        ext W; simp [S_ne]
      rw [heq]
      refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
      exact hN₀_cont.comp ((ContinuousLinearMap.apply ℝ (State d) x).continuous.comp toCLM_continuous)
    have hsub : Submonoid.closure {X : Mat d | ∃ i ∈ K, ∃ s : ℝ, 0 ≤ s ∧ X = U i s} ≤
        Submonoid.mk ⟨S_ne, fun {A B} hA hB x => by
          rw [toCLM_mul]; exact (hA (toCLM B x)).trans (hB x)⟩ (fun x => by
          rw [toCLM_one]; exact le_rfl) := by
      refine Submonoid.closure_le.mpr ?_
      rintro _ ⟨i, hi, s, hs, rfl⟩ x
      obtain ⟨T, hT, hT_ne⟩ := hU i hi s hs
      simpa [N₀, hind_mk hT x] using hT_ne (mk x)
    exact fun W hW => closure_minimal hsub hS_closed hW
  -- All `L j s` (`s ≥ 0`) have `N₀ (L j s x) ≤ exp (b' * s) * N₀ x`
  have hL_bd : ∀ j ∈ K, ∀ s : ℝ, 0 ≤ s → ∀ x : State d,
      N₀ (toCLM (L j s) x) ≤ Real.exp (b' * s) * N₀ x := fun j hj s hs x => by
    obtain ⟨T, hT, hT_bd⟩ := hL j hj s hs
    simpa [N₀, hind_mk hT x] using hT_bd (mk x)
  -- Induction on `Reduced K (fastSet K) i j v X`
  have hred_ind : ∀ {i j : K} {v : ℝ} {X : Rect (ell j.val) (ell i.val)},
      Reduced K (fastSet K) i j v X →
      (v = 0 ∧ ∃ he : j = i, X = he ▸ (1 : Mat (ell i.val))) ∨
      ∃ Y : Mat d, X = q j.val * Y * J i.val ∧
        ∀ x : State d, N₀ (toCLM Y x) ≤ Real.exp (b' * v) * N₀ x := by
    intro i j v X hred
    induction hred with
    | start => exact Or.inl ⟨rfl, rfl, rfl⟩
    | @mark j t X prev k s hs W hW ih =>
      right
      rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨Y, rfl, hY⟩
      · refine ⟨W * L j.val s, ?_, fun x => ?_⟩
        · simp only [L, Matrix.mul_assoc]
          have hqJ : q j.val * J j.val = (1 : Mat (ell j.val)) := q_mul_J hM j.property
          rw [← hqJ]
        · rw [zero_add, toCLM_mul]
          exact (hW_ne W hW _).trans (hL_bd j.val j.property s hs.le x)
      · refine ⟨W * L j.val s * Y, ?_, fun x => ?_⟩
        · simp only [L, Matrix.mul_assoc]
        · rw [toCLM_mul, toCLM_mul]
          calc N₀ (toCLM W (toCLM (L j.val s) (toCLM Y x)))
              ≤ N₀ (toCLM (L j.val s) (toCLM Y x)) := hW_ne W hW _
            _ ≤ Real.exp (b' * s) * N₀ (toCLM Y x) := hL_bd j.val j.property s hs.le _
            _ ≤ Real.exp (b' * s) * (Real.exp (b' * t) * N₀ x) := by gcongr; exact hY x
            _ = Real.exp (b' * (t + s)) * N₀ x := by
                rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  -- Bound `slowWorst K (fastSet K) t` at rate `b`
  obtain ⟨B_Jq, hBJq1, hBJq⟩ := uniform_Jq_bound hM
  obtain ⟨C_M, hCM1, hCM⟩ := uniform_slow_exp_bound hM (lt_of_le_of_lt hsb' (EReal.coe_lt_coe_iff.mpr hb'b))
  let C_tot : ℝ := C_M * max 1 (B_Jq ^ 2 * (C₂ / C₁))
  refine growth_le_of_exp_bound (C := C_tot) (T := 1) (by positivity) fun t ht => ?_
  refine iSup_le fun i => iSup_le fun j => iSup_le fun X => iSup_le fun v =>
    iSup_le fun hred => iSup_le fun hvt => ENNReal.ofReal_le_ofReal ?_
  have hv_nn : 0 ≤ v := by
    clear hvt; induction hred with
    | start => exact le_rfl
    | mark _ _ s hs _ _ ih => linarith
  have hX_bd : ‖X‖ ≤ max 1 (B_Jq ^ 2 * (C₂ / C₁)) * Real.exp (b * v) := by
    rcases hred_ind hred with ⟨rfl, rfl, rfl⟩ | ⟨Y, rfl, hY⟩
    · rw [mul_zero, Real.exp_zero, mul_one]
      have : ‖(1 : Mat (ell j.val))‖ ≤ 1 := by
        let : NeZero (ell j.val) := ⟨by have := (hM.2.2.2 j.val j.property).1; omega⟩
        simp
      exact this.trans (le_max_left _ _)
    · have hYn : ‖Y‖ ≤ (C₂ / C₁) * Real.exp (b' * v) := by
        rw [← norm_toCLM]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
        have hC1 : ‖toCLM Y x‖ ≤ C₁⁻¹ * N₀ (toCLM Y x) := by
          have := (hequiv₀ (toCLM Y x)).1; rwa [le_inv_mul_iff₀ hC₁]
        calc ‖toCLM Y x‖ ≤ C₁⁻¹ * N₀ (toCLM Y x) := hC1
          _ ≤ C₁⁻¹ * (Real.exp (b' * v) * N₀ x) := by gcongr; exact hY x
          _ ≤ C₁⁻¹ * (Real.exp (b' * v) * (C₂ * ‖x‖)) := by gcongr; exact (hequiv₀ x).2
          _ = (C₂ / C₁) * Real.exp (b' * v) * ‖x‖ := by ring
      calc ‖q j.val * Y * J i.val‖
          ≤ ‖q j.val‖ * ‖Y‖ * ‖J i.val‖ :=
            (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ B_Jq * ((C₂ / C₁) * Real.exp (b' * v)) * B_Jq := by
            gcongr
            · exact (hBJq j.val j.property).2
            · exact (hBJq i.val i.property).1
        _ = B_Jq ^ 2 * (C₂ / C₁) * Real.exp (b' * v) := by ring
        _ ≤ max 1 (B_Jq ^ 2 * (C₂ / C₁)) * Real.exp (b * v) := by
            gcongr
            exact le_max_right _ _
  calc ‖exp ((t - v) • M j.val) * X‖
      ≤ ‖exp ((t - v) • M j.val)‖ * ‖X‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (C_M * Real.exp (b * (t - v))) * (max 1 (B_Jq ^ 2 * (C₂ / C₁)) * Real.exp (b * v)) := by
        gcongr; exact hCM j.val j.property (t - v) (sub_nonneg.mpr hvt)
    _ = C_tot * (Real.exp (b * (t - v)) * Real.exp (b * v)) := by simp only [C_tot]; ring
    _ = C_tot * Real.exp (b * t) := by rw [← Real.exp_add]; congr 2; ring

/-- Part A of Theorem 1.3. -/
theorem theorem_1_3_partA {d : ℕ} (K : Set (Mode d)) (hM : Model K) :
    (Bounded (fastSet K) →
      ∃ l : ℝ, Tendsto (exponent K) (𝓝[>] 0) (𝓝 (l : EReal)) ∧
        slowMax K ≤ bar K ∧ bar K ≤ tilde K ∧ tilde K ≤ (l : EReal) ∧
        ∀ r : ℝ, l < r → UniformBound K r) ∧
    (∀ r : ℝ, UniformBound K r → Bounded (fastSet K)) := by
  refine ⟨fun hB => ?_, fun r ⟨c, δ, hc, hδ, hub⟩ =>
    bounded_fastSet_of_uniformBound hM.2.1 hc hδ hub⟩
  have hInv := whole_invariant (K := K) hM.1
  have hBq := whole_bounded_quotientFast hM.1 hB
  have hres := (proof_4_3 d K hM (bounded_resets_of_bounded_fastSet hB)).2 hB
  have h1 : lowerLimit K = upperLimit K := hres.1
  have h2 : upperLimit K = contactRate K (whole hM.1) := hres.2
  have hlt_top : contactRate K (whole hM.1) < ⊤ := contactRate_lt_top hM hInv hBq
  have hge_a : slowMax K ≤ contactRate K (whole hM.1) := slowMax_le_contactRate (whole hM.1)
  obtain ⟨a, _, _, ha_eq, _, _, _⟩ := slowMax_eq_coe_and_attained hM
  have hne_bot : contactRate K (whole hM.1) ≠ ⊥ := by
    intro h; rw [h, ha_eq] at hge_a; exact absurd hge_a (by simp)
  let l : ℝ := (contactRate K (whole hM.1)).toReal
  have hl_eq : contactRate K (whole hM.1) = (l : EReal) := (EReal.coe_toReal hlt_top.ne hne_bot).symm
  refine ⟨l, ?_, slowMax_le_bar hM, bar_le_tilde, ?_, ?_⟩
  · have hlim_inf : liminf (exponent K) (𝓝[>] 0) = (l : EReal) := by
      change lowerLimit K = (l : EReal); rw [h1, h2, hl_eq]
    have hlim_sup : limsup (exponent K) (𝓝[>] 0) = (l : EReal) := by
      change upperLimit K = (l : EReal); rw [h2, hl_eq]
    exact tendsto_of_liminf_eq_limsup hlim_inf hlim_sup
  · rw [← hl_eq]; exact tilde_le_contactRate_whole hM hB
  · intro r hr
    exact uniformBound_of_gt_contactRate hM hB (by rw [hl_eq]; exact EReal.coe_lt_coe_iff.mpr hr)

end ImpulsiveProof

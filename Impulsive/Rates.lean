module
public import Impulsive.Proof.Model
public import Impulsive.Proof.Slow
public import DAE.Rates
public import DAE.Spectral

/-!
# General growth-rate, word, and observation lemmas

Bridges `Mat n` under `Matrix.Norms.L2Operator` to `SwitchedDAE.Op (EuclideanSpace ℝ (Fin n))`,
provides word algebra (concatenation, repetition, time rescaling), and derives general upper and
lower bounds for `Impulsive.growth`, `Impulsive.exponent`, `Impulsive.bar`, and `Impulsive.tilde`.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator ENNReal

namespace ImpulsiveProof

/-! ### Isometric bridge to continuous linear endomorphisms on Euclidean space -/

/-- Isometric `ℝ`-algebra equivalence from square real matrices (with the L2 operator norm)
to continuous linear endomorphisms of `EuclideanSpace ℝ (Fin n)`. -/
def toCLM {n : ℕ} (X : Mat n) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) X

@[simp] lemma norm_toCLM {n : ℕ} (X : Mat n) : ‖toCLM X‖ = ‖X‖ := rfl

lemma toCLM_one {n : ℕ} : toCLM (1 : Mat n) = 1 :=
  map_one (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))

lemma toCLM_zero {n : ℕ} : toCLM (0 : Mat n) = 0 :=
  map_zero (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))

lemma toCLM_add {n : ℕ} (X Y : Mat n) : toCLM (X + Y) = toCLM X + toCLM Y :=
  map_add (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) X Y

lemma toCLM_sub {n : ℕ} (X Y : Mat n) : toCLM (X - Y) = toCLM X - toCLM Y :=
  map_sub (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) X Y

lemma toCLM_smul {n : ℕ} (c : ℝ) (X : Mat n) : toCLM (c • X) = c • toCLM X :=
  map_smul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) c X

lemma toCLM_mul {n : ℕ} (X Y : Mat n) : toCLM (X * Y) = toCLM X * toCLM Y :=
  map_mul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) X Y

lemma toCLM_pow {n : ℕ} (X : Mat n) (k : ℕ) : toCLM (X ^ k) = (toCLM X) ^ k :=
  map_pow (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) X k

lemma toCLM_continuous {n : ℕ} : Continuous (toCLM (n := n)) :=
  (Isometry.of_dist_eq fun X Y => by
    rw [dist_eq_norm, dist_eq_norm, ← toCLM_sub, norm_toCLM]).continuous

lemma toCLM_exp {n : ℕ} (X : Mat n) : toCLM (exp X) = exp (toCLM X) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat n)
  let := NormedAlgebra.restrictScalars ℚ ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  let e : Mat n →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
  have h1 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • toCLM (X ^ k)) (toCLM (exp X)) := by
    have hh := (exp_series_hasSum_exp' (𝕂 := ℝ) X).map e.toLinearMap.toAddMonoidHom e.continuous
    refine hh.congr_fun fun k => ?_
    change (k.factorial : ℝ)⁻¹ • toCLM (X ^ k) = toCLM ((k.factorial : ℝ)⁻¹ • X ^ k)
    exact (toCLM_smul _ _).symm
  have h2 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • toCLM (X ^ k)) (exp (toCLM X)) := by
    simpa only [toCLM_pow] using exp_series_hasSum_exp' (𝕂 := ℝ) (toCLM X)
  exact h1.unique h2

/-! ### Word algebra -/

variable {d : ℕ} {K : Set (Mode d)}

@[simp] lemma duration_nil : duration ([] : Word K) = 0 := by simp [duration]

@[simp] lemma duration_cons (a : K × Set.Ioi (0 : ℝ)) (w : Word K) :
    duration (a :: w) = a.2.val + duration w := by simp [duration]

lemma duration_append (w₁ w₂ : Word K) :
    duration (w₁ ++ w₂) = duration w₁ + duration w₂ := by
  simp [duration]

lemma duration_nonneg (w : Word K) : 0 ≤ duration w := by
  induction w with
  | nil => simp
  | cons a w ih => exact add_nonneg (le_of_lt a.2.property) ih

@[simp] lemma product_nil (H : Mode d → Mat d) : product H ([] : Word K) = 1 := by
  simp [product]

@[simp] lemma product_singleton (H : Mode d → Mat d) (a : K × Set.Ioi (0 : ℝ)) :
    product H [a] = R a.1.val * exp (a.2.val • H a.1.val) := by
  simp [product]

lemma product_append (H : Mode d → Mat d) (w₁ w₂ : Word K) :
    product H (w₁ ++ w₂) = product H w₂ * product H w₁ := by
  simp [product, List.reverse_append]

lemma product_cons (H : Mode d → Mat d) (a : K × Set.Ioi (0 : ℝ)) (w : Word K) :
    product H (a :: w) = product H w * (R a.1.val * exp (a.2.val • H a.1.val)) := by
  simpa using product_append H [a] w

/-- Repeat a word `m` times chronologically. -/
def repeatWord (m : ℕ) (w : Word K) : Word K :=
  (List.replicate m w).flatten

lemma duration_repeatWord (m : ℕ) (w : Word K) :
    duration (repeatWord m w) = (m : ℝ) * duration w := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih =>
    simp only [repeatWord, List.replicate_succ, List.flatten_cons, duration_append] at ih ⊢
    rw [ih]
    push_cast
    ring

lemma product_repeatWord (H : Mode d → Mat d) (m : ℕ) (w : Word K) :
    product H (repeatWord m w) = (product H w) ^ m := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih =>
    simp only [repeatWord, List.replicate_succ, List.flatten_cons, product_append] at ih ⊢
    rw [ih, pow_succ]

/-- Rescale all positive durations in a word by a positive scalar `c`. -/
def scaleWord (c : ℝ) (hc : 0 < c) (w : Word K) : Word K :=
  w.map fun a => (a.1, ⟨c * a.2.val, mul_pos hc a.2.property⟩)

lemma duration_scaleWord (c : ℝ) (hc : 0 < c) (w : Word K) :
    duration (scaleWord c hc w) = c * duration w := by
  induction w with
  | nil => simp [scaleWord]
  | cons a w ih =>
    simp only [scaleWord, List.map_cons, duration_cons] at ih ⊢
    rw [ih]
    ring

lemma physical_smul_eq (ε : ℝ) (hε : ε ≠ 0) (j : Mode d) (s : ℝ) :
    (ε * s) • physical ε j = s • (F j + ε • G j) := by
  simp only [physical, smul_add, smul_smul]
  rw [mul_assoc, mul_comm s ε⁻¹, ← mul_assoc, mul_inv_cancel₀ hε, one_mul]
  rw [mul_comm ε s]

lemma product_physical_scaleWord (ε : ℝ) (hε : 0 < ε) (w : Word K) :
    product (physical ε) (scaleWord ε hε w) = product (fun j => F j + ε • G j) w := by
  induction w with
  | nil => simp [scaleWord]
  | cons a w ih =>
    simp only [scaleWord, List.map_cons, product_cons] at ih ⊢
    rw [ih, physical_smul_eq ε hε.ne']

lemma product_zero_eq_fast (w : Word K) :
    product (fun j => F j + (0 : ℝ) • G j) w =
      (w.reverse.map fun a => U a.1.val a.2.val).prod := by
  simp [product, U]

/-! ### Growth-rate bounds -/

lemma worst_le_ofReal {ε t c : ℝ} (_hc : 0 ≤ c)
    (h : ∀ X : Mat d, Observed K ε t X → ‖X‖ ≤ c) :
    worst K ε t ≤ ENNReal.ofReal c := by
  simp only [worst, iSup_le_iff]
  exact fun X hX => ENNReal.ofReal_le_ofReal (h X hX)

lemma observed_le_worst {ε t : ℝ} {X : Mat d} (hX : Observed K ε t X) :
    ENNReal.ofReal ‖X‖ ≤ worst K ε t :=
  le_iSup_of_le X (le_iSup_of_le hX le_rfl)

lemma growth_le_of_exp_bound {f : ℝ → ℝ≥0∞} {C b T : ℝ} (hC : 0 < C)
    (hf : ∀ t ≥ T, f t ≤ ENNReal.ofReal (C * Real.exp (b * t))) :
    growth f ≤ (b : EReal) := by
  rw [growth, limsup_le_iff]
  intro z hz
  obtain ⟨r, hr, hz'⟩ := EReal.exists_between_coe_real hz
  have hbr : 0 < r - b := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr)
  have hT_ev : ∀ᶠ t : ℝ in atTop, C ≤ Real.exp ((r - b) * t) := by
    have ht : Tendsto (fun t : ℝ => (r - b) * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hbr tendsto_id
    filter_upwards [ht.eventually (eventually_ge_atTop (Real.log C))] with t h
    have := Real.exp_le_exp.mpr h
    rwa [Real.exp_log hC] at this
  filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (0 : ℝ), hT_ev] with t ht ht0 hCt
  have hle : f t ≤ ENNReal.ofReal (Real.exp (r * t)) := by
    refine (hf t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    calc C * Real.exp (b * t)
        ≤ Real.exp ((r - b) * t) * Real.exp (b * t) :=
          mul_le_mul_of_nonneg_right hCt (Real.exp_pos _).le
      _ = Real.exp (r * t) := by rw [← Real.exp_add]; ring_nf
  exact lt_of_le_of_lt ((SwitchedDAE.log_rate_le ht0).mpr hle) hz'

lemma le_growth_of_exp_bound {f : ℝ → ℝ≥0∞} {C b T : ℝ} (hC : 0 < C)
    (hf : ∀ t ≥ T, ENNReal.ofReal (C * Real.exp (b * t)) ≤ f t) :
    (b : EReal) ≤ growth f := by
  by_contra! hn
  obtain ⟨r, hr, hrb⟩ := EReal.exists_between_coe_real hn
  have hbr : 0 < b - r := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hrb)
  have hlim := eventually_lt_of_limsup_lt hr
  have hbig : ∀ᶠ t : ℝ in atTop, Real.exp ((b - r) * t) > C⁻¹ := by
    have ht : Tendsto (fun t : ℝ => (b - r) * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hbr tendsto_id
    exact ht.eventually (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop C⁻¹))
  have ⟨t, ht1, ht2, ht3, ht4⟩ :=
    ((eventually_ge_atTop T).and ((eventually_gt_atTop (0 : ℝ)).and
      (hlim.and hbig))).exists
  have hlt : f t < ENNReal.ofReal (Real.exp (r * t)) := by
    by_contra hnot
    push Not at hnot
    exact absurd ((SwitchedDAE.le_log_rate ht2).mpr hnot) (not_le_of_gt ht3)
  have hge : ENNReal.ofReal (Real.exp (r * t)) ≤ f t := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hf t ht1)
    have : 1 < C * Real.exp ((b - r) * t) := by
      have := mul_lt_mul_of_pos_left ht4 hC
      rwa [mul_inv_cancel₀ hC.ne'] at this
    calc Real.exp (r * t)
        = 1 * Real.exp (r * t) := (one_mul _).symm
      _ ≤ (C * Real.exp ((b - r) * t)) * Real.exp (r * t) :=
          mul_le_mul_of_nonneg_right this.le (Real.exp_pos _).le
      _ = C * Real.exp (b * t) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  exact not_lt_of_ge hge hlt

lemma exponent_le_of_bound {ε b C : ℝ} (hC : 0 < C)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ X : Mat d, Observed K ε t X → ‖X‖ ≤ C * Real.exp (b * t)) :
    exponent K ε ≤ (b : EReal) :=
  growth_le_of_exp_bound hC (T := 0) fun t ht =>
    worst_le_ofReal (mul_nonneg hC.le (Real.exp_pos _).le) (h t ht)

lemma exponent_le_iff_eventually {ε : ℝ} {a : EReal} :
    exponent K ε ≤ a ↔ ∀ b : ℝ, a < b →
      ∀ᶠ t in atTop, ∀ X : Mat d, Observed K ε t X → ‖X‖ ≤ Real.exp (b * t) := by
  rw [exponent, growth, limsup_le_iff]
  constructor
  · intro H b hb
    filter_upwards [H b hb, eventually_gt_atTop (0 : ℝ)] with t h ht
    intro X hX
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp
      ((observed_le_worst hX).trans ((SwitchedDAE.log_rate_le ht).mp h.le))
  · intro H z hz
    obtain ⟨b, hb, hz'⟩ := EReal.exists_between_coe_real hz
    filter_upwards [H b hb, eventually_gt_atTop (0 : ℝ)] with t h ht
    exact lt_of_le_of_lt
      ((SwitchedDAE.log_rate_le ht).mpr (worst_le_ofReal (Real.exp_pos _).le h)) hz'

/-- A repeated completed word yields a lower bound on the physical exponent. -/
lemma periodic_word_le_exponent (hK : K.Nonempty) {ε : ℝ} (w : Word K) (hw : 0 < duration w) :
    (ENNReal.ofReal (gelfandRadius (toCLM (product (physical ε) w)))).log / (duration w : EReal) ≤
      exponent K ε := by
  by_contra! hn
  obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real hn
  have h := (exponent_le_iff_eventually.mp (le_refl (exponent K ε))) b hb
  have lm : Tendsto (fun m : ℕ => (m : ℝ) * duration w) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hw
  obtain ⟨m, hm, he⟩ := ((eventually_gt_atTop (0 : ℕ)).and (lm.eventually h)).exists
  obtain ⟨j₀, hj₀⟩ := hK
  have hobs : Observed K ε ((m : ℝ) * duration w) ((product (physical ε) w) ^ m) :=
    ⟨repeatWord m w, j₀, hj₀, 0, le_rfl, by rw [duration_repeatWord, add_zero],
      by simp [product_repeatWord]⟩
  have hbd : ‖(toCLM (product (physical ε) w)) ^ m‖ ≤ Real.exp (b * ((m : ℝ) * duration w)) := by
    rw [← toCLM_pow, norm_toCLM]
    exact he _ hobs
  have he' := (gelfandRadius_pow_le_norm_pow (toCLM (product (physical ε) w)) hm.ne').trans hbd
  rw [show b * ((m : ℝ) * duration w) = (m : ℝ) * (b * duration w) by ring,
    Real.exp_nat_mul] at he'
  have hle : gelfandRadius (toCLM (product (physical ε) w)) ≤ Real.exp (b * duration w) :=
    le_of_pow_le_pow_left₀ hm.ne' (Real.exp_pos _).le he'
  exact hb'.not_ge ((SwitchedDAE.log_rate_le hw).mpr (ENNReal.ofReal_le_ofReal hle))

/-- Corollary for a fast-clock word at physical duration `ε * duration w`. -/
lemma periodic_fast_word_le_exponent (hK : K.Nonempty) {ε : ℝ} (hε : 0 < ε)
    (w : Word K) (hw : 0 < duration w) :
    (ENNReal.ofReal (gelfandRadius (toCLM (product (fun j => F j + ε • G j) w)))).log /
      ((ε * duration w : ℝ) : EReal) ≤ exponent K ε := by
  have := periodic_word_le_exponent hK (ε := ε) (scaleWord ε hε w)
    (by rw [duration_scaleWord]; exact mul_pos hε hw)
  rwa [duration_scaleWord, product_physical_scaleWord] at this

/-- An uninterrupted single-mode flow yields a lower bound on the physical exponent. -/
lemma single_flow_le_exponent {ε : ℝ} {i : Mode d} (hi : i ∈ K) {t : ℝ} (ht : 0 < t) :
    (ENNReal.ofReal (gelfandRadius (toCLM (exp (t • physical ε i))))).log / (t : EReal) ≤
      exponent K ε := by
  by_contra! hn
  obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real hn
  have h := (exponent_le_iff_eventually.mp (le_refl (exponent K ε))) b hb
  have lm : Tendsto (fun m : ℕ => (m : ℝ) * t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const ht
  obtain ⟨m, hm, he⟩ := ((eventually_gt_atTop (0 : ℕ)).and (lm.eventually h)).exists
  have hobs : Observed K ε ((m : ℝ) * t) ((exp (t • physical ε i)) ^ m) := by
    refine ⟨[], i, hi, (m : ℝ) * t, mul_nonneg (Nat.cast_nonneg m) ht.le, by simp, ?_⟩
    simp only [product_nil, mul_one]
    have hpow : ∀ k : ℕ, (exp (t • physical ε i)) ^ k = exp (((k : ℝ) * t) • physical ε i) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, add_smul]
        let := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
        exact (exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)).symm
    exact hpow m
  have hbd : ‖(toCLM (exp (t • physical ε i))) ^ m‖ ≤ Real.exp (b * ((m : ℝ) * t)) := by
    rw [← toCLM_pow, norm_toCLM]
    exact he _ hobs
  have he' := (gelfandRadius_pow_le_norm_pow (toCLM (exp (t • physical ε i))) hm.ne').trans hbd
  rw [show b * ((m : ℝ) * t) = (m : ℝ) * (b * t) by ring, Real.exp_nat_mul] at he'
  have hle : gelfandRadius (toCLM (exp (t • physical ε i))) ≤ Real.exp (b * t) :=
    le_of_pow_le_pow_left₀ hm.ne' (Real.exp_pos _).le he'
  exact hb'.not_ge ((SwitchedDAE.log_rate_le ht).mpr (ENNReal.ofReal_le_ofReal hle))

/-! ### Basic relations between `fastSet`, `resets`, `bar`, `tilde`, and `UniformBound` -/

lemma one_mem_closedProducts (T : Set (Mat d)) : (1 : Mat d) ∈ closedProducts T :=
  subset_closure (Submonoid.one_mem _)

lemma mul_mem_closedProducts {T : Set (Mat d)} {X Y : Mat d}
    (hX : X ∈ closedProducts T) (hY : Y ∈ closedProducts T) :
    X * Y ∈ closedProducts T := by
  have h := map_mem_closure₂ continuous_mul hX hY (fun a ha b hb => Submonoid.mul_mem _ ha hb)
  exact h

lemma mem_closedProducts_of_mem {T : Set (Mat d)} {X : Mat d} (hX : X ∈ T) :
    X ∈ closedProducts T :=
  subset_closure (Submonoid.subset_closure hX)

lemma one_mem_fastSet : (1 : Mat d) ∈ fastSet K :=
  one_mem_closedProducts _

lemma U_mem_fastSet {i : Mode d} (hi : i ∈ K) {s : ℝ} (hs : 0 ≤ s) :
    U i s ∈ fastSet K :=
  mem_closedProducts_of_mem ⟨i, hi, s, hs, rfl⟩

lemma R_mem_fastSet {i : Mode d} (hi : i ∈ K) : R i ∈ fastSet K := by
  have := U_mem_fastSet hi (s := 0) le_rfl
  simpa [U] using this

lemma fastSet_isClosed : IsClosed (fastSet K) := isClosed_closure

lemma fastSet_mul_mem {X Y : Mat d} (hX : X ∈ fastSet K) (hY : Y ∈ fastSet K) :
    X * Y ∈ fastSet K :=
  mul_mem_closedProducts hX hY

lemma bounded_closedProducts_of_subset {T : Set (Mat d)} {c : ℝ}
    (hc : ∀ X ∈ (Submonoid.closure T : Set (Mat d)), ‖X‖ ≤ c) :
    Bounded (closedProducts T) :=
  ⟨c, fun _ hX => closure_minimal (s := (Submonoid.closure T : Set (Mat d)))
    (t := {Y | ‖Y‖ ≤ c}) hc (isClosed_le continuous_norm continuous_const) hX⟩

lemma bounded_resets_of_bounded_fastSet (h : Bounded (fastSet K)) :
    Bounded (closedProducts (R '' K)) := by
  obtain ⟨c, hc⟩ := h
  refine bounded_closedProducts_of_subset (c := c) fun X hX => ?_
  have hsub : (Submonoid.closure (R '' K) : Set (Mat d)) ⊆ fastSet K := by
    change Submonoid.closure (R '' K) ≤ (Submonoid.closure (R '' K) : Set (Mat d)) |> fun _ => _
    intro X hX
    induction hX using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact R_mem_fastSet hi
    | one => exact one_mem_fastSet
    | mul x y _ _ ihx ihy => exact fastSet_mul_mem ihx ihy
  exact hc X (hsub hX)

lemma bar_le_tilde : bar K ≤ tilde K := by
  have hmono : ∀ t : ℝ, slowWorst K {1} t ≤ slowWorst K (fastSet K) t := by
    intro t
    refine iSup_mono fun i => iSup_mono fun j => iSup_mono fun X =>
      iSup_mono fun v => iSup₂_le fun hred hvt => ?_
    have hred' : Reduced K (fastSet K) i j v X := by
      clear hvt
      induction hred with
      | start => exact .start
      | mark _ k s hs W hW ih =>
        rw [Set.mem_singleton_iff] at hW
        subst hW
        exact .mark ih k s hs 1 one_mem_fastSet
    exact le_iSup_of_le hred' (le_iSup_of_le hvt le_rfl)
  exact limsup_le_limsup <| (eventually_ge_atTop (0 : ℝ)).mono fun t ht =>
    EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr ht)
      (ENNReal.log_monotone (hmono t))

lemma liminf_le_limsup_exponent :
    liminf (exponent K) (𝓝[>] 0) ≤ limsup (exponent K) (𝓝[>] 0) :=
  liminf_le_limsup

/-- Converse of Theorem 1.3: a uniform bound at ANY real rate forces `fastSet K` to be bounded. -/
lemma bounded_fastSet_of_uniformBound (hK : K.Nonempty) {r c δ : ℝ} (_hc : 0 < c) (hδ : 0 < δ)
    (hub : ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ t : ℝ, 0 ≤ t → ∀ X : Mat d, Observed K ε t X → ‖X‖ ≤ c * Real.exp (r * t)) :
    Bounded (fastSet K) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
  have hword : ∀ w : Word K, ‖product (fun j => F j + (0 : ℝ) • G j) w‖ ≤ c := by
    intro w
    obtain ⟨j₀, hj₀⟩ := hK
    have hlim : Tendsto (fun ε : ℝ => ‖product (fun j => F j + ε • G j) w‖)
        (𝓝[>] 0) (𝓝 ‖product (fun j => F j + (0 : ℝ) • G j) w‖) := by
      refine (Continuous.tendsto ?_ 0).mono_left nhdsWithin_le_nhds |>.norm
      induction w with
      | nil => simpa using continuous_const
      | cons a w ih =>
        simp only [product_cons]
        refine ih.mul (continuous_const.mul ?_)
        have hlin : Continuous (fun ε : ℝ => a.2.val • (F a.1.val + ε • G a.1.val)) :=
          by fun_prop
        exact NormedSpace.exp_continuous.comp hlin
    have hbound : Tendsto (fun ε : ℝ => c * Real.exp (r * (ε * duration w))) (𝓝[>] 0) (𝓝 c) := by
      have : Tendsto (fun ε : ℝ => r * (ε * duration w)) (𝓝[>] 0) (𝓝 0) := by
        have hcont : Continuous (fun ε : ℝ => r * (ε * duration w)) := by fun_prop
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using (Real.continuous_exp.tendsto 0).comp this |>.const_mul c
    refine le_of_tendsto_of_tendsto hlim hbound ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hobs : Observed K ε (ε * duration w) (product (fun j => F j + ε • G j) w) :=
      ⟨scaleWord ε hε.1 w, j₀, hj₀, 0, le_rfl,
        by rw [duration_scaleWord, add_zero],
        by simp [product_physical_scaleWord]⟩
    exact hub ε hε.1 hε.2 _ (mul_nonneg hε.1.le (duration_nonneg w)) _ hobs
  have hgen : ∀ l : List (K × {s : ℝ // 0 ≤ s}),
      ‖(l.reverse.map fun a => U a.1.val a.2.val).prod‖ ≤ c := by
    intro l
    have hpos : ∀ η : ℝ, 0 < η →
        ‖(l.reverse.map fun a => U a.1.val (a.2.val + η)).prod‖ ≤ c := by
      intro η hη
      have hw := hword (l.map fun a => (a.1, ⟨a.2.val + η, show 0 < a.2.val + η by linarith [a.2.property, hη]⟩))
      rw [product_zero_eq_fast] at hw
      simpa [List.map_reverse, List.map_map, Function.comp_def] using hw
    have hcont : Continuous (fun η : ℝ => ‖(l.reverse.map fun a => U a.1.val (a.2.val + η)).prod‖) := by
      refine Continuous.norm ?_
      induction l.reverse with
      | nil => simpa using continuous_const
      | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons]
        refine Continuous.mul ?_ ih
        have hlin : Continuous (fun η : ℝ => (a.2.val + η) • F a.1.val) := by fun_prop
        exact continuous_const.mul (NormedSpace.exp_continuous.comp hlin)
    have hlim : Tendsto (fun η : ℝ => ‖(l.reverse.map fun a => U a.1.val (a.2.val + η)).prod‖)
        (𝓝[>] 0) (𝓝 ‖(l.reverse.map fun a => U a.1.val a.2.val).prod‖) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hlim (Filter.mem_of_superset self_mem_nhdsWithin fun η hη => hpos η hη)
  have hrepr : ∀ X ∈ (Submonoid.closure {Y | ∃ i ∈ K, ∃ s : ℝ, 0 ≤ s ∧ Y = U i s} : Set (Mat d)),
      ∃ l : List (K × {s : ℝ // 0 ≤ s}), X = (l.reverse.map fun a => U a.1.val a.2.val).prod := by
    intro X hX
    induction hX using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, s, hs, rfl⟩ := hx
      exact ⟨[(⟨i, hi⟩, ⟨s, hs⟩)], by simp⟩
    | one => exact ⟨[], by simp⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨lx, rfl⟩ := ihx
      obtain ⟨ly, rfl⟩ := ihy
      refine ⟨ly ++ lx, ?_⟩
      simp [List.reverse_append]
  refine bounded_closedProducts_of_subset (c := c) fun X hX => ?_
  obtain ⟨l, rfl⟩ := hrepr X hX
  exact hgen l

end ImpulsiveProof

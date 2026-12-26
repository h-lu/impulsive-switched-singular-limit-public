module
public import Contact43.Upper
public import Impulsive.BergerWang

/-!
# Sliding-window lower bound and completion of Theorem 4.3

Proves:
1. `restrictWord` window algebra (active length, additive derivative, cut decomposition).
2. Countable-basis diagonal limit `ℋ` of `(Y_w(ε_n)^V, ε_n |w|)` for `ε_n |w| ≤ 1`.
3. Adapted norm `N` on `V.Space` via `lemma_norm` applied to `ℋ ∪ {(L_i(t)^V, t)}`.
4. Discrete-block sliding-window inequality yielding `contactRate K V ≤ lowerLimit K`.
5. `uniformBound_of_gt_contactRate` and whole-space equality under `Bounded (fastSet K)`.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace MeasureTheory intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace ImpulsiveProof

variable {d : ℕ} {K : Set (Mode d)}

/-! ### Window restriction on `Word K` -/

/-- Restrict a word `w` so the perturbation is active only on the fast-time interval `[a, b]`. -/
def restrictWord (w : Word K) (a b : ℝ) : List (ActiveDwell K) :=
  match w with
  | [] => []
  | dw :: rest =>
    let s := dw.2.val
    let t₁ := max 0 (min s a)
    let t₂ := max 0 (min s b)
    (dw.1, dw.2, t₁, max t₁ t₂) :: restrictWord rest (a - s) (b - s)

lemma restrictWord_valid (w : Word K) {a b : ℝ} (hab : a ≤ b) :
    ∀ x ∈ restrictWord w a b, x.Valid := by
  induction w generalizing a b with
  | nil => simp [restrictWord]
  | cons dw rest ih =>
    intro x hx
    simp only [restrictWord, List.mem_cons] at hx
    rcases hx with rfl | hx
    · refine ⟨le_max_left _ _, le_max_left _ _, ?_⟩
      dsimp only
      refine max_le (max_le dw.2.property.le (min_le_left _ _))
        (max_le dw.2.property.le (min_le_left _ _))
    · exact ih (by linarith) x hx

lemma activeTotal_restrictWord (w : Word K) {a b : ℝ} (hab : a ≤ b) :
    activeTotal (restrictWord w a b) =
      max 0 (min (duration w) b) - max 0 (min (duration w) a) := by
  induction w generalizing a b with
  | nil => simp [restrictWord, activeTotal, duration]
  | cons dw rest ih =>
    have hs : 0 < dw.2.val := dw.2.property
    have hr_nn : 0 ≤ duration rest := duration_nonneg rest
    simp only [restrictWord, activeTotal, ActiveDwell.activeLen, List.map_cons, List.sum_cons,
      duration_cons]
    have hmax_eq : max (max 0 (min dw.2.val a)) (max 0 (min dw.2.val b)) = max 0 (min dw.2.val b) :=
      max_eq_right (max_le_max le_rfl (min_le_min le_rfl hab))
    have ih' := ih (a := a - dw.2.val) (b := b - dw.2.val) (by linarith)
    simp only [activeTotal, ActiveDwell.activeLen] at ih'
    rw [hmax_eq, ih']
    -- Case split on where `a` and `b` fall relative to `0` and `dw.2.val`
    have hsub : ∀ x : ℝ, (max 0 (min dw.2.val x)) + max 0 (min (duration rest) (x - dw.2.val)) =
        max 0 (min (dw.2.val + duration rest) x) := fun x => by
      by_cases h1 : x ≤ 0
      · have h2 : x - dw.2.val ≤ 0 := by linarith
        simp [min_eq_right (h1.trans hs.le), max_eq_left h1,
              min_eq_right (h2.trans hr_nn), max_eq_left h2,
              min_eq_right (h1.trans (add_nonneg hs.le hr_nn))]
      · push Not at h1
        by_cases h2 : x ≤ dw.2.val
        · have h3 : x - dw.2.val ≤ 0 := by linarith
          simp [min_eq_right h2, max_eq_right h1.le,
                min_eq_right (h3.trans hr_nn), max_eq_left h3,
                min_eq_right (by linarith : x ≤ dw.2.val + duration rest)]
        · push Not at h2
          simp only [min_eq_left h2.le, max_eq_right hs.le]
          by_cases h3 : x ≤ dw.2.val + duration rest
          · have h4 : x - dw.2.val ≤ duration rest := by linarith
            simp [min_eq_right h4, max_eq_right (by linarith : 0 ≤ x - dw.2.val),
                  min_eq_right h3, max_eq_right h1.le]
          · push Not at h3
            have h4 : duration rest ≤ x - dw.2.val := by linarith
            simp [min_eq_left h4, max_eq_right hr_nn,
                  min_eq_left h3.le, max_eq_right (by linarith : 0 ≤ dw.2.val + duration rest)]
    linarith [hsub a, hsub b]

lemma activeDeriv_restrictWord_add (w : Word K) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    activeDeriv (restrictWord w a c) + activeDeriv (restrictWord w c b) =
      activeDeriv (restrictWord w a b) := by
  induction w generalizing a c b with
  | nil => simp [restrictWord, activeDeriv]
  | cons dw rest ih =>
    simp only [restrictWord, activeDeriv]
    have hP0 : activeProduct (restrictWord rest (a - dw.2.val) (c - dw.2.val)) 0 =
        activeProduct (restrictWord rest (c - dw.2.val) (b - dw.2.val)) 0 ∧
        activeProduct (restrictWord rest (c - dw.2.val) (b - dw.2.val)) 0 =
        activeProduct (restrictWord rest (a - dw.2.val) (b - dw.2.val)) 0 := by
      have hto : ∀ x y : ℝ, ActiveDwell.toWord (restrictWord rest x y) = rest := fun x y => by
        clear ih
        induction rest generalizing x y with
        | nil => simp [restrictWord, ActiveDwell.toWord]
        | cons e tl ihl =>
          simp only [restrictWord, ActiveDwell.toWord, List.map_cons]
          exact congrArg (e :: ·) (ihl _ _)
      constructor
      · simp only [activeProduct_zero_eq]; rw [hto, hto]
      · simp only [activeProduct_zero_eq]; rw [hto, hto]
    have hd_add : dwellDeriv dw.1.val dw.2.val
          (max 0 (min dw.2.val a)) (max (max 0 (min dw.2.val a)) (max 0 (min dw.2.val c))) +
        dwellDeriv dw.1.val dw.2.val
          (max 0 (min dw.2.val c)) (max (max 0 (min dw.2.val c)) (max 0 (min dw.2.val b))) =
        dwellDeriv dw.1.val dw.2.val
          (max 0 (min dw.2.val a)) (max (max 0 (min dw.2.val a)) (max 0 (min dw.2.val b))) := by
      have h1 : max (max 0 (min dw.2.val a)) (max 0 (min dw.2.val c)) = max 0 (min dw.2.val c) :=
        max_eq_right (max_le_max le_rfl (min_le_min le_rfl hac))
      have h2 : max (max 0 (min dw.2.val c)) (max 0 (min dw.2.val b)) = max 0 (min dw.2.val b) :=
        max_eq_right (max_le_max le_rfl (min_le_min le_rfl hcb))
      have h3 : max (max 0 (min dw.2.val a)) (max 0 (min dw.2.val b)) = max 0 (min dw.2.val b) :=
        max_eq_right (max_le_max le_rfl (min_le_min le_rfl (hac.trans hcb)))
      rw [h1, h2, h3]
      unfold dwellDeriv
      rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals]
      · exact ((((continuous_mat_exp_smul (F dw.1.val)).comp (continuous_const.sub continuous_id)).mul
          continuous_const).mul (continuous_mat_exp_smul (F dw.1.val))).intervalIntegrable _ _
      · exact ((((continuous_mat_exp_smul (F dw.1.val)).comp (continuous_const.sub continuous_id)).mul
          continuous_const).mul (continuous_mat_exp_smul (F dw.1.val))).intervalIntegrable _ _
    rw [hP0.1, hP0.2, ← add_assoc,
      show activeProduct (restrictWord rest (a - dw.2.val) (b - dw.2.val)) 0 *
            dwellDeriv dw.1.val dw.2.val (max 0 (min dw.2.val a))
              (max (max 0 (min dw.2.val a)) (max 0 (min dw.2.val c))) +
          activeDeriv (restrictWord rest (a - dw.2.val) (c - dw.2.val)) * U dw.1.val dw.2.val +
          activeProduct (restrictWord rest (a - dw.2.val) (b - dw.2.val)) 0 *
            dwellDeriv dw.1.val dw.2.val (max 0 (min dw.2.val c))
              (max (max 0 (min dw.2.val c)) (max 0 (min dw.2.val b))) =
          activeProduct (restrictWord rest (a - dw.2.val) (b - dw.2.val)) 0 *
            (dwellDeriv dw.1.val dw.2.val (max 0 (min dw.2.val a))
              (max (max 0 (min dw.2.val a)) (max 0 (min dw.2.val c))) +
             dwellDeriv dw.1.val dw.2.val (max 0 (min dw.2.val c))
              (max (max 0 (min dw.2.val c)) (max 0 (min dw.2.val b)))) +
          activeDeriv (restrictWord rest (a - dw.2.val) (c - dw.2.val)) * U dw.1.val dw.2.val by
          simp [mul_add]; abel,
      hd_add, add_assoc,
      show activeDeriv (restrictWord rest (a - dw.2.val) (c - dw.2.val)) * U dw.1.val dw.2.val +
          activeDeriv (restrictWord rest (c - dw.2.val) (b - dw.2.val)) * U dw.1.val dw.2.val =
          (activeDeriv (restrictWord rest (a - dw.2.val) (c - dw.2.val)) +
            activeDeriv (restrictWord rest (c - dw.2.val) (b - dw.2.val))) * U dw.1.val dw.2.val by
          rw [add_mul],
      ih (by linarith) (by linarith)]

lemma activeDeriv_restrictWord_full (w : Word K) :
    activeDeriv (restrictWord w 0 (duration w)) = variation w := by
  have heq : restrictWord w 0 (duration w) = wordToActive w := by
    have hgen : ∀ (u : Word K) {b : ℝ}, duration u ≤ b →
        restrictWord u 0 b = wordToActive u := by
      intro u
      induction u with
      | nil => intro b _; simp [restrictWord, wordToActive]
      | cons dw rest ih =>
        intro b hb
        simp only [duration_cons] at hb
        have hs : 0 < dw.2.val := dw.2.property
        have h1 : restrictWord (dw :: rest) 0 b =
            (dw.1, dw.2, 0, dw.2.val) :: restrictWord rest (-dw.2.val) (b - dw.2.val) := by
          simp [restrictWord, min_eq_right hs.le,
            min_eq_left (by linarith [duration_nonneg rest] : dw.2.val ≤ b),
            max_eq_right hs.le]
        have hneg : ∀ (v : Word K) {a b : ℝ}, a ≤ 0 → duration v ≤ b →
            restrictWord v a b = wordToActive v := by
          intro v
          induction v with
          | nil => intro _ _ _ _; simp [restrictWord, wordToActive]
          | cons e tl ihv =>
            intro a b ha hb
            simp only [duration_cons] at hb
            have he : 0 < e.2.val := e.2.property
            have hta : max 0 (min e.2.val a) = 0 :=
              max_eq_left ((min_le_right _ _).trans ha)
            have htb : max 0 (min e.2.val b) = e.2.val := by
              rw [min_eq_left (by linarith [duration_nonneg tl] : e.2.val ≤ b), max_eq_right he.le]
            simp only [restrictWord, hta, htb, max_eq_right he.le, wordToActive, List.map_cons]
            exact congrArg _ (ihv (by linarith) (by linarith))
        rw [h1, hneg rest (by linarith) (by linarith)]
        rfl
    exact hgen w le_rfl
  rw [heq, activeDeriv_wordToActive]

/-- If `[a, b]` lies outside `[0, duration w]` (i.e. `b ≤ 0` or `duration w ≤ a`),
the restricted active product equals `Yword w 0`. -/
lemma activeProduct_restrictWord_outside (w : Word K) {a b : ℝ} (hab : a ≤ b)
    (hout : b ≤ 0 ∨ duration w ≤ a) (z : ℝ) :
    activeProduct (restrictWord w a b) z = Yword w 0 := by
  induction w generalizing a b with
  | nil => simp [restrictWord, Yword]
  | cons dw rest ih =>
    have hs : 0 < dw.2.val := dw.2.property
    simp only [restrictWord, activeProduct_cons, Yword, product_cons]
    rcases hout with hb0 | hda
    · have ha0 : a ≤ 0 := hab.trans hb0
      have ht1 : max 0 (min dw.2.val a) = 0 := max_eq_left ((min_le_right _ _).trans ha0)
      have ht2 : max 0 (min dw.2.val b) = 0 := max_eq_left ((min_le_right _ _).trans hb0)
      rw [ht1, ht2, max_self, ih (by linarith) (Or.inl (by linarith))]
      let _ := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
      simp only [dwellActive, U, Yword, sub_self, zero_smul, add_zero, NormedSpace.exp_zero,
        Matrix.mul_one, Matrix.one_mul, sub_zero]
    · simp only [duration_cons] at hda
      have hda' : dw.2.val ≤ a := by linarith [duration_nonneg rest]
      have hdb' : dw.2.val ≤ b := hda'.trans hab
      have ht1 : max 0 (min dw.2.val a) = dw.2.val := by
        rw [min_eq_left hda', max_eq_right hs.le]
      have ht2 : max 0 (min dw.2.val b) = dw.2.val := by
        rw [min_eq_left hdb', max_eq_right hs.le]
      rw [ht1, ht2, max_self, ih (by linarith) (Or.inr (by linarith))]
      let _ := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
      simp only [dwellActive, U, Yword, sub_self, zero_smul, add_zero, NormedSpace.exp_zero,
        Matrix.mul_one, Matrix.one_mul]

/-- Structural decomposition of `activeProduct (restrictWord w a b) z` for `0 ≤ a < b ≤ duration w`. -/
lemma activeProduct_restrictWord_decomp (w : Word K) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ duration w) (z : ℝ) :
    (∃ (pre suf : Word K) (d₁ : K × Set.Ioi (0 : ℝ)) (t₁ t₂ : ℝ),
      0 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ d₁.2.val ∧ t₂ - t₁ = b - a ∧
      activeProduct (restrictWord w a b) z =
        Yword suf 0 * dwellActive d₁.1.val d₁.2.val t₁ t₂ z * Yword pre 0) ∨
    (∃ (pre mid suf : Word K) (d₁ d₂ : K × Set.Ioi (0 : ℝ)) (t₁ t₂ : ℝ),
      0 ≤ t₁ ∧ t₁ < d₁.2.val ∧ 0 < t₂ ∧ t₂ ≤ d₂.2.val ∧
      (d₁.2.val - t₁) + duration mid + t₂ = b - a ∧
      activeProduct (restrictWord w a b) z =
        Yword suf 0 * dwellActive d₂.1.val d₂.2.val 0 t₂ z * Yword mid z *
          dwellActive d₁.1.val d₁.2.val t₁ d₁.2.val z * Yword pre 0) := by
  induction w generalizing a b with
  | nil => simp [duration] at hb; linarith
  | cons dw rest ih =>
    simp only [duration_cons] at hb
    have hs : 0 < dw.2.val := dw.2.property
    simp only [restrictWord, activeProduct_cons]
    by_cases ha_in : a < dw.2.val
    · -- First cut `a` lies inside `dw`
      have ht1 : max 0 (min dw.2.val a) = a := by rw [min_eq_right ha_in.le, max_eq_right ha]
      rw [ht1]
      by_cases hb_in : b ≤ dw.2.val
      · -- Both cuts lie inside `dw` (Case 1)
        have ht2 : max 0 (min dw.2.val b) = b := by rw [min_eq_right hb_in, max_eq_right (ha.trans hab.le)]
        rw [ht2, max_eq_right hab.le,
          activeProduct_restrictWord_outside rest (by linarith) (Or.inl (by linarith))]
        exact Or.inl ⟨[], rest, dw, a, b, ha, hab, hb_in, rfl, by simp [Yword]⟩
      · -- `b > dw.2.val`: `b` lies in `rest` (Case 2)
        push Not at hb_in
        have ht2 : max 0 (min dw.2.val b) = dw.2.val := by rw [min_eq_left hb_in.le, max_eq_right hs.le]
        rw [ht2, max_eq_right ha_in.le]
        -- Helper: split `rest` at `b' = b - dw.2.val > 0`
        have hcut_left : ∀ (u : Word K) {c : ℝ}, 0 < c → c ≤ duration u →
            ∃ (mid suf : Word K) (d₂ : K × Set.Ioi (0 : ℝ)) (t₂ : ℝ),
              0 < t₂ ∧ t₂ ≤ d₂.2.val ∧ duration mid + t₂ = c ∧
              ∀ x : ℝ, x ≤ 0 →
                activeProduct (restrictWord u x c) z =
                  Yword suf 0 * dwellActive d₂.1.val d₂.2.val 0 t₂ z * Yword mid z := by
          intro u
          induction u with
          | nil => intro c hc hle; simp [duration] at hle; linarith
          | cons e tl ihu =>
            intro c hc hle
            simp only [duration_cons] at hle
            have he : 0 < e.2.val := e.2.property
            by_cases hc_in : c ≤ e.2.val
            · refine ⟨[], tl, e, c, hc, hc_in, by simp, fun x hx => ?_⟩
              simp only [restrictWord, activeProduct_cons,
                max_eq_left ((min_le_right e.2.val x).trans hx),
                min_eq_right hc_in, max_eq_right hc.le, max_eq_right hc.le]
              rw [activeProduct_restrictWord_outside tl (by linarith) (Or.inl (by linarith))]
              simp [Yword]
            · push Not at hc_in
              obtain ⟨mid, suf, d₂, t₂, ht2p, ht2le, hsum, heq⟩ :=
                ihu (c := c - e.2.val) (by linarith) (by linarith)
              refine ⟨e :: mid, suf, d₂, t₂, ht2p, ht2le,
                by simp only [duration_cons]; linarith, fun x hx => ?_⟩
              simp only [restrictWord, activeProduct_cons,
                max_eq_left ((min_le_right e.2.val x).trans hx),
                min_eq_left hc_in.le, max_eq_right he.le,
                dwellActive_full]
              rw [heq (x - e.2.val) (by linarith)]
              simp [Yword, product_cons, Matrix.mul_assoc]
        obtain ⟨mid, suf, d₂, t₂, ht2p, ht2le, hsum, heq⟩ :=
          hcut_left rest (c := b - dw.2.val) (by linarith) (by linarith)
        have hb_eq : max 0 (min (b - dw.2.val) (duration rest)) = b - dw.2.val := by
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        have heq' := heq (a - dw.2.val) (by linarith)
        rw [heq']
        exact Or.inr ⟨[], mid, suf, dw, d₂, a, t₂, ha, ha_in, ht2p, ht2le, by linarith,
          by simp [Yword, Matrix.mul_assoc]⟩
    · -- `a ≥ dw.2.val`: `dw` is completely outside `[a, b]`, recurse on `rest`
      push Not at ha_in
      have ht1 : max 0 (min dw.2.val a) = dw.2.val := by rw [min_eq_left ha_in, max_eq_right hs.le]
      have ht2 : max 0 (min dw.2.val b) = dw.2.val := by
        rw [min_eq_left (ha_in.trans hab.le), max_eq_right hs.le]
      rw [ht1, ht2, max_self]
      have hdw_eq : dwellActive dw.1.val dw.2.val dw.2.val dw.2.val z = U dw.1.val dw.2.val := by
        let _ := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
        simp [dwellActive, U, NormedSpace.exp_zero, Matrix.mul_one]
      rcases ih (a := a - dw.2.val) (b := b - dw.2.val) (by linarith) (by linarith) (by linarith) with
        ⟨pre, suf, d₁, t₁, t₂, h1, h2, h3, hlen, heq⟩ |
        ⟨pre, mid, suf, d₁, d₂, t₁, t₂, h1, h2, h3, h4, hlen, heq⟩
      · left
        refine ⟨dw :: pre, suf, d₁, t₁, t₂, h1, h2, h3, by linarith, ?_⟩
        rw [heq, hdw_eq]; simp [Yword, product_cons, U, Matrix.mul_assoc]
      · right
        refine ⟨dw :: pre, mid, suf, d₁, d₂, t₁, t₂, h1, h2, h3, h4, by linarith, ?_⟩
        rw [heq, hdw_eq]; simp [Yword, product_cons, U, Matrix.mul_assoc]

/-! ### Countable-basis diagonal extraction for the Hausdorff limit `ℋ` -/

/-- Given a sequence of sets `E : ℕ → Set α` in a second-countable metric space, extract a
strictly monotone subsequence `φ` such that every basis element is either eventually met by
`E (φ k)` or eventually disjoint from it. -/
private lemma exists_kuratowski_subseq {α : Type*} [Nonempty α] [PseudoMetricSpace α]
    [SecondCountableTopology α] (E : ℕ → Set α) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ (p : α), (∀ δ > 0, ∃ᶠ k in atTop, ∃ q ∈ E (φ k), dist q p < δ) →
        ∀ δ > 0, ∀ᶠ k in atTop, ∃ q ∈ E (φ k), dist q p < δ := by
  obtain ⟨b, hb_ct, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis α
  have hb_ne : b.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : (Set.univ : Set α) = ∅ := by
      have := hb_basis.sUnion_eq
      rw [h] at this; simpa using this.symm
    exact (Set.univ_nonempty.ne_empty this).elim
  -- Enumerate b as B : ℕ → Set α
  obtain ⟨B, hB_surj⟩ := (Set.countable_iff_exists_surjective hb_ne).mp hb_ct
  -- Recursively choose nested strictly monotone subsequences
  have hstep : ∀ (ψ : ℕ → ℕ) (S : Set α), StrictMono ψ →
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ (∀ k, ∃ j ≥ k, ψ' k = ψ j) ∧
        ((∀ k, (E (ψ' k) ∩ S).Nonempty) ∨ (∀ k, E (ψ' k) ∩ S = ∅)) := by
    intro ψ S hψ
    by_cases hinf : {j : ℕ | (E (ψ j) ∩ S).Nonempty}.Infinite
    · let e := hinf.natEmbedding
      -- Order-preserving enumeration of the infinite set
      have hsub : ∀ m, ∃ j, j > m ∧ (E (ψ j) ∩ S).Nonempty := fun m => by
        obtain ⟨j, hj, hgt⟩ := hinf.exists_gt m
        exact ⟨j, hgt, hj⟩
      choose next hnext_gt hnext_mem using hsub
      let idx : ℕ → ℕ := Nat.rec (Classical.choose hinf.nonempty) (fun _ i => next i)
      have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k => hnext_gt (idx k)
      have hidx_ge : ∀ k, k ≤ idx k := hidx_mono.id_le
      refine ⟨fun k => ψ (idx k), hψ.comp hidx_mono, fun k => ⟨idx k, hidx_ge k, rfl⟩, Or.inl ?_⟩
      intro k
      cases k with
      | zero => exact Classical.choose_spec hinf.nonempty
      | succ k => exact hnext_mem (idx k)
    · rw [Set.not_infinite] at hinf
      obtain ⟨N, hN⟩ := hinf.bddAbove
      refine ⟨fun k => ψ (k + (N + 1)), hψ.comp (fun _ _ h => by omega),
        fun k => ⟨k + (N + 1), by omega, rfl⟩, Or.inr ?_⟩
      intro k
      by_contra hne
      have hmem : k + (N + 1) ∈ {j | (E (ψ j) ∩ S).Nonempty} := Set.nonempty_iff_ne_empty.mpr hne
      have := hN hmem; omega
  let recData : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m cur =>
      ⟨Classical.choose (hstep cur.1 (B m).val cur.2),
       (Classical.choose_spec (hstep cur.1 (B m).val cur.2)).1⟩
  have hnest : ∀ m k, ∃ j ≥ k, (recData (m + 1)).1 k = (recData m).1 j := fun m k =>
    (Classical.choose_spec (hstep (recData m).1 (B m).val (recData m).2)).2.1 k
  have hdec : ∀ m, (∀ k, (E ((recData (m + 1)).1 k) ∩ (B m).val).Nonempty) ∨
      (∀ k, E ((recData (m + 1)).1 k) ∩ (B m).val = ∅) := fun m =>
    (Classical.choose_spec (hstep (recData m).1 (B m).val (recData m).2)).2.2
  have hsub_all : ∀ m n, m ≤ n → ∀ k, ∃ j, (recData n).1 k = (recData m).1 j := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => intro k; exact ⟨k, rfl⟩
    | succ n _ ih =>
      intro k
      obtain ⟨j₁, _, hj₁⟩ := hnest n k
      obtain ⟨j₂, hj₂⟩ := ih j₁
      exact ⟨j₂, hj₁.trans hj₂⟩
  let φ : ℕ → ℕ := fun k => (recData k).1 k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
    obtain ⟨j, hj, heq⟩ := hnest k (k + 1)
    change (recData k).1 k < (recData (k + 1)).1 (k + 1)
    rw [heq]
    exact (recData k).2 (by omega)
  refine ⟨φ, hφ_mono, fun p hfreq δ hδ => ?_⟩
  obtain ⟨U, hUb, hpU, hUsub⟩ := hb_basis.exists_subset_of_mem_open (Metric.mem_ball_self hδ) Metric.isOpen_ball
  obtain ⟨m, hm⟩ := hB_surj ⟨U, hUb⟩
  have hBm : (B m).val = U := congrArg Subtype.val hm
  rcases hdec m with hall | hemp
  · filter_upwards [eventually_ge_atTop (m + 1)] with k hk
    obtain ⟨j, hj⟩ := hsub_all (m + 1) k hk k
    have hne : (E (φ k) ∩ U).Nonempty := by
      rw [← hBm]; change (E ((recData k).1 k) ∩ (B m).val).Nonempty; rw [hj]; exact hall j
    obtain ⟨q, hqE, hqU⟩ := hne
    exact ⟨q, hqE, hUsub hqU⟩
  · exfalso
    obtain ⟨δ', hδ', hball⟩ := Metric.isOpen_iff.mp (hb_basis.isOpen hUb) p hpU
    have hev : ∀ᶠ k in atTop, E (φ k) ∩ U = ∅ := by
      filter_upwards [eventually_ge_atTop (m + 1)] with k hk
      obtain ⟨j, hj⟩ := hsub_all (m + 1) k hk k
      rw [← hBm]; change E ((recData k).1 k) ∩ (B m).val = ∅; rw [hj]; exact hemp j
    have hbad := (hfreq δ' hδ').and_eventually hev
    obtain ⟨k, ⟨q, hqE, hqd⟩, hkemp⟩ := hbad.exists
    have hqU : q ∈ U := hball hqd
    have : q ∈ (∅ : Set α) := by rw [← hkemp]; exact ⟨hqE, hqU⟩
    exact this

/-! ### Uniform exterior approximation for `Lemma 4.5` -/

/-- Shorten the unperturbed outer tail of `exp (v • F i)` to `min v (ε^(-1/2))` with generator
`F i + ε • G i`. The error is uniformly `o(1)` as `ε → 0⁺`. -/
private lemma shorten_outer_tail {K : Set (Mode d)} (hM : Model K) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∀ i ∈ K, ∀ v : ℝ, 0 ≤ v →
      ‖exp (min v ((Real.sqrt ε)⁻¹) • (F i + ε • G i)) - exp (v • F i)‖ < η := by
  obtain ⟨Cd, γ, hCd, hγ, hdec⟩ := single_dwell_fast_decay hM
  obtain ⟨CF, _, MG, hCF, _, hMG, hCF_bd, _, hMG_bd⟩ := uniform_fast_constants hM
  -- Choose threshold `T` so `2 * Cd * exp (-γ * T) < η / 2`
  let T : ℝ := max 0 (Real.log (4 * Cd / η + 2) / γ + 1)
  have hT_nn : 0 ≤ T := le_max_left _ _
  have hdec_T : ∀ i ∈ K, ∀ s : ℝ, T ≤ s → ‖exp (s • F i) - proj i‖ < η / 4 := by
    intro i hi s hs
    have hlog : Real.log (4 * Cd / η + 2) < γ * s := by
      have h1 : Real.log (4 * Cd / η + 2) / γ + 1 ≤ s := (le_max_right _ _).trans hs
      have h2 := mul_le_mul_of_nonneg_left h1 hγ.le
      rw [mul_add, mul_div_cancel₀ _ hγ.ne', mul_one] at h2
      linarith
    have he := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log (by positivity)] at he
    have hinv : Real.exp (-γ * s) < η / (4 * Cd) := by
      rw [show -γ * s = -(γ * s) by ring, Real.exp_neg,
          show η / (4 * Cd) = (4 * Cd / η)⁻¹ by field_simp]
      exact inv_strictAnti₀ (by positivity) (by linarith)
    calc ‖exp (s • F i) - proj i‖ ≤ Cd * Real.exp (-γ * s) := hdec i hi s (hT_nn.trans hs)
      _ < Cd * (η / (4 * Cd)) := mul_lt_mul_of_pos_left hinv hCd
      _ = η / 4 := by field_simp [hCd.ne']
  -- Choose `δ` so `1 / √ε ≥ T` and `CF^2 * MG * √ε * exp (CF * MG * √ε) < η / 2`
  haveI : NeZero d := ⟨by have := hM.1; omega⟩
  have hT1 : 0 < T + 1 := by linarith
  let δ : ℝ := min 1 (min ((1 / (T + 1)) ^ 2) ((η / (2 * CF ^ 2 * MG * Real.exp (CF * MG) + 1)) ^ 2))
  refine ⟨δ, by positivity, fun ε hε0 hεδ i hi v hv => ?_⟩
  have hε1 : ε ≤ 1 := (hεδ.trans_le (min_le_left _ _)).le
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsq_le1 : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt hε1
  have hinv_ge : T ≤ (Real.sqrt ε)⁻¹ := by
    have h1 : ε < (1 / (T + 1)) ^ 2 := hεδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : Real.sqrt ε < 1 / (T + 1) := by
      have := Real.sqrt_lt_sqrt hε0.le h1
      rwa [Real.sqrt_sq (by positivity)] at this
    have h5 : T + 1 < (Real.sqrt ε)⁻¹ := by
      rw [lt_inv_comm₀ hT1 hsq_pos]
      simpa [one_div] using h2
    linarith
  let v' := min v (Real.sqrt ε)⁻¹
  have hv'_nn : 0 ≤ v' := le_min hv (inv_nonneg.mpr hsq_pos.le)
  have hv'_le : v' ≤ (Real.sqrt ε)⁻¹ := min_le_right _ _
  have hεv' : ε * v' ≤ Real.sqrt ε := by
    calc ε * v' ≤ ε * (Real.sqrt ε)⁻¹ := mul_le_mul_of_nonneg_left hv'_le hε0.le
      _ = Real.sqrt ε := by
          rw [show ε * (Real.sqrt ε)⁻¹ = Real.sqrt ε * Real.sqrt ε * (Real.sqrt ε)⁻¹ by
            rw [Real.mul_self_sqrt hε0.le]]
          exact mul_inv_cancel_right₀ hsq_pos.ne' _
  have hpart1 : ‖exp (v' • (F i + ε • G i)) - exp (v' • F i)‖ < η / 2 := by
    have hdiff0 := norm_exp_add_sub_le_of_exp_bound (A := F i) (B := ε • G i) (C := CF)
      (by linarith) (hCF_bd i hi) hv'_nn
    have hBn : ‖ε • G i‖ ≤ ε * MG := by
      rw [norm_smul, Real.norm_of_nonneg hε0.le]
      exact mul_le_mul_of_nonneg_left (hMG_bd i hi) hε0.le
    have hdiff : ‖exp (v' • (F i + ε • G i)) - exp (v' • F i)‖ ≤
        CF ^ 2 * MG * ε * v' * Real.exp (CF * MG * ε * v') :=
      hdiff0.trans (by
        calc CF ^ 2 * ‖ε • G i‖ * v' * Real.exp (CF * ‖ε • G i‖ * v')
            ≤ CF ^ 2 * (ε * MG) * v' * Real.exp (CF * (ε * MG) * v') := by gcongr
          _ = CF ^ 2 * MG * ε * v' * Real.exp (CF * MG * ε * v') := by ring_nf)
    have hsq_b : Real.sqrt ε < η / (2 * CF ^ 2 * MG * Real.exp (CF * MG) + 1) := by
      have h1 : ε < (η / (2 * CF ^ 2 * MG * Real.exp (CF * MG) + 1)) ^ 2 :=
        hεδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have := Real.sqrt_lt_sqrt hε0.le h1
      rwa [Real.sqrt_sq (by positivity)] at this
    calc _ ≤ CF ^ 2 * MG * ε * v' * Real.exp (CF * MG * ε * v') := hdiff
      _ = CF ^ 2 * MG * (ε * v') * Real.exp (CF * MG * (ε * v')) := by ring
      _ ≤ CF ^ 2 * MG * Real.sqrt ε * Real.exp (CF * MG * Real.sqrt ε) := by gcongr
      _ ≤ CF ^ 2 * MG * Real.sqrt ε * Real.exp (CF * MG * 1) := by gcongr
      _ = (CF ^ 2 * MG * Real.exp (CF * MG)) * Real.sqrt ε := by rw [mul_one]; ring
      _ < (2 * CF ^ 2 * MG * Real.exp (CF * MG) + 1) *
            (η / (2 * CF ^ 2 * MG * Real.exp (CF * MG) + 1)) / 2 := by
          have hpos : 0 < CF ^ 2 * MG * Real.exp (CF * MG) := by positivity
          have hm := mul_lt_mul_of_pos_left hsq_b
            (by positivity : 0 < 2 * CF ^ 2 * MG * Real.exp (CF * MG) + 1)
          rw [mul_div_cancel₀ _ (by positivity)] at hm
          nlinarith
      _ = η / 2 := by field_simp [show 2 * CF ^ 2 * MG * Real.exp (CF * MG) + 1 ≠ 0 by positivity]
  have hpart2 : ‖exp (v' • F i) - exp (v • F i)‖ < η / 2 := by
    by_cases hle : v ≤ (Real.sqrt ε)⁻¹
    · simp [v', min_eq_left hle]; linarith
    · push Not at hle
      have hv'_eq : v' = (Real.sqrt ε)⁻¹ := min_eq_right hle.le
      rw [hv'_eq]
      have h1 := hdec_T i hi (Real.sqrt ε)⁻¹ hinv_ge
      have h2 := hdec_T i hi v (hinv_ge.trans hle.le)
      have htri := norm_add_le (exp ((Real.sqrt ε)⁻¹ • F i) - proj i) (proj i - exp (v • F i))
      rw [sub_add_sub_cancel, norm_sub_rev (proj i)] at htri
      linarith
  have htri := norm_add_le (exp (v' • (F i + ε • G i)) - exp (v' • F i)) (exp (v' • F i) - exp (v • F i))
  rw [sub_add_sub_cancel] at htri
  linarith

/-- Replace a single cut dwell `dwellActive i s t₁ t₂ ε` with a completed dwell of generator
`F i + ε • G i` whose exterior segments are shortened to `min (s - t₂) (ε^(-1/2))` and
`min t₁ (ε^(-1/2))`. -/
private lemma approx_cut_dwell {K : Set (Mode d)} (hM : Model K) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ i ∈ K, ∀ (s t₁ t₂ : ℝ), 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ s → ε * (t₂ - t₁) ≤ 1 →
      let s' := min (s - t₂) (Real.sqrt ε)⁻¹ + (t₂ - t₁) + min t₁ (Real.sqrt ε)⁻¹
      ‖R i * exp (s' • (F i + ε • G i)) - dwellActive i s t₁ t₂ ε‖ < η ∧
      |ε * (s' - (t₂ - t₁))| ≤ 2 * Real.sqrt ε := by
  obtain ⟨CF, MR, MG, hCF, hMR, hMG, hCF_bd, hMR_bd, hMG_bd⟩ := uniform_fast_constants hM
  let M_int := CF * Real.exp (CF * MG)
  let η' := η / (2 * MR * M_int * (CF + η / (2 * MR * M_int) + 1) + 1)
  have hη' : 0 < η' := by positivity
  obtain ⟨δs, hδs, hsh⟩ := shorten_outer_tail hM hη'
  refine ⟨min δs (min 1 (η / (2 * MR * M_int * (2 * CF + 1) + 1))), by positivity,
    fun ε hε0 hεδ i hi s t₁ t₂ ht1 h12 ht2 hphys => ?_⟩
  have hεs : ε < δs := hεδ.trans_le (min_le_left _ _)
  have hε1 : ε ≤ 1 := (hεδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  let v₁ := t₁
  let v₂ := s - t₂
  let τ := t₂ - t₁
  let v₁' := min v₁ (Real.sqrt ε)⁻¹
  let v₂' := min v₂ (Real.sqrt ε)⁻¹
  have hv₁_nn : 0 ≤ v₁ := ht1
  have hv₂_nn : 0 ≤ v₂ := sub_nonneg.mpr ht2
  have hτ_nn : 0 ≤ τ := sub_nonneg.mpr h12
  have hlen : |ε * ((v₂' + τ + v₁') - τ)| ≤ 2 * Real.sqrt ε := by
    have hnn : 0 ≤ v₂' + v₁' := add_nonneg (le_min hv₂_nn (inv_nonneg.mpr hsq_pos.le))
      (le_min hv₁_nn (inv_nonneg.mpr hsq_pos.le))
    have hle : v₂' + v₁' ≤ 2 * (Real.sqrt ε)⁻¹ := by
      linarith [min_le_right v₂ (Real.sqrt ε)⁻¹, min_le_right v₁ (Real.sqrt ε)⁻¹]
    rw [show (v₂' + τ + v₁') - τ = v₂' + v₁' by ring,
        abs_of_nonneg (mul_nonneg hε0.le hnn)]
    calc ε * (v₂' + v₁') ≤ ε * (2 * (Real.sqrt ε)⁻¹) := mul_le_mul_of_nonneg_left hle hε0.le
      _ = 2 * Real.sqrt ε := by
          rw [show ε * (2 * (Real.sqrt ε)⁻¹) = 2 * (Real.sqrt ε * (Real.sqrt ε * (Real.sqrt ε)⁻¹)) by
            rw [← mul_assoc (Real.sqrt ε), Real.mul_self_sqrt hε0.le]; ring,
            mul_inv_cancel₀ hsq_pos.ne', mul_one]
  refine ⟨?_, hlen⟩
  haveI : NeZero d := ⟨by have := hM.1; omega⟩
  have hA1 := hsh ε hε0 hεs i hi v₁ hv₁_nn
  have hA2 := hsh ε hε0 hεs i hi v₂ hv₂_nn
  have hint_bd : ‖exp (τ • (F i + ε • G i))‖ ≤ M_int := by
    have h0 := norm_exp_add_le_of_exp_bound (A := F i) (B := ε • G i) (C := CF)
      (by linarith) (hCF_bd i hi) hτ_nn
    have hBn : ‖ε • G i‖ ≤ ε * MG := by
      rw [norm_smul, Real.norm_of_nonneg hε0.le]
      exact mul_le_mul_of_nonneg_left (hMG_bd i hi) hε0.le
    exact h0.trans (by
      simp only [M_int]
      have : CF * ‖ε • G i‖ * τ ≤ CF * MG := by
        calc CF * ‖ε • G i‖ * τ ≤ CF * (ε * MG) * τ := by gcongr
          _ = CF * MG * (ε * τ) := by ring
          _ ≤ CF * MG * 1 := by gcongr
          _ = CF * MG := mul_one _
      gcongr)
  have hsplit : exp ((v₂' + τ + v₁') • (F i + ε • G i)) -
      exp (v₂ • F i) * exp (τ • (F i + ε • G i)) * exp (v₁ • F i) =
      (exp (v₂' • (F i + ε • G i)) - exp (v₂ • F i)) * exp (τ • (F i + ε • G i)) *
        exp (v₁' • (F i + ε • G i)) +
      exp (v₂ • F i) * exp (τ • (F i + ε • G i)) *
        (exp (v₁' • (F i + ε • G i)) - exp (v₁ • F i)) := by
    rw [mat_exp_add_smul, mat_exp_add_smul]
    simp [mul_sub, sub_mul]
  have h1_n : ‖exp (v₁' • (F i + ε • G i))‖ ≤ CF + η' := by
    have htri := norm_add_le (exp (v₁' • (F i + ε • G i)) - exp (v₁ • F i)) (exp (v₁ • F i))
    rw [sub_add_cancel] at htri
    linarith [hCF_bd i hi v₁ hv₁_nn]
  have hprod : ‖exp ((v₂' + τ + v₁') • (F i + ε • G i)) -
      exp (v₂ • F i) * exp (τ • (F i + ε • G i)) * exp (v₁ • F i)‖ ≤
      η' * M_int * (CF + η') + CF * M_int * η' := by
    rw [hsplit]
    have ht1_n : ‖(exp (v₂' • (F i + ε • G i)) - exp (v₂ • F i)) * exp (τ • (F i + ε • G i)) *
        exp (v₁' • (F i + ε • G i))‖ ≤ η' * M_int * (CF + η') := by
      calc _ ≤ ‖exp (v₂' • (F i + ε • G i)) - exp (v₂ • F i)‖ * ‖exp (τ • (F i + ε • G i))‖ *
                ‖exp (v₁' • (F i + ε • G i))‖ :=
              (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
                (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ η' * M_int * (CF + η') := by gcongr
    have ht2_n : ‖exp (v₂ • F i) * exp (τ • (F i + ε • G i)) *
        (exp (v₁' • (F i + ε • G i)) - exp (v₁ • F i))‖ ≤ CF * M_int * η' := by
      calc _ ≤ ‖exp (v₂ • F i)‖ * ‖exp (τ • (F i + ε • G i))‖ *
                ‖exp (v₁' • (F i + ε • G i)) - exp (v₁ • F i)‖ :=
              (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
                (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ CF * M_int * η' := by gcongr; exact hCF_bd i hi v₂ hv₂_nn
    exact (norm_add_le _ _).trans (add_le_add ht1_n ht2_n)
  have hη'_small : MR * (η' * M_int * (CF + η') + CF * M_int * η') < η := by
    have hMM_pos : 0 < MR * M_int := by positivity
    have hCF_nn : 0 ≤ CF := by linarith
    have hη'_le : η' ≤ η / (2 * MR * M_int) := by
      simp only [η']
      refine div_le_div_of_nonneg_left hη.le (by positivity) ?_
      have hnonneg : 0 ≤ CF + η / (2 * MR * M_int) := by positivity
      have : 2 * MR * M_int ≤ 2 * MR * M_int * (CF + η / (2 * MR * M_int) + 1) := by nlinarith
      linarith
    have hterm : MR * M_int * (2 * CF + η' + 1) * η' ≤
        MR * M_int * (2 * CF + η / (2 * MR * M_int) + 1) * η' := by gcongr
    have hden : 2 * MR * M_int * (CF + η / (2 * MR * M_int) + 1) + 1 >
        MR * M_int * (2 * CF + η / (2 * MR * M_int) + 1) := by
      have : 0 ≤ MR * M_int * (η / (2 * MR * M_int)) := by positivity
      nlinarith
    have hlt : MR * M_int * (2 * CF + η / (2 * MR * M_int) + 1) * η' < η := by
      simp only [η']
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    have hle : MR * (η' * M_int * (CF + η') + CF * M_int * η') ≤
        MR * M_int * (2 * CF + η' + 1) * η' := by
      have hrew : MR * (η' * M_int * (CF + η') + CF * M_int * η') =
          MR * M_int * (2 * CF + η') * η' := by ring
      rw [hrew]
      nlinarith [mul_pos hMM_pos hη']
    linarith
  have heq_sub : R i * exp ((v₂' + τ + v₁') • (F i + ε • G i)) - dwellActive i s t₁ t₂ ε =
      R i * (exp ((v₂' + τ + v₁') • (F i + ε • G i)) -
        exp (v₂ • F i) * exp (τ • (F i + ε • G i)) * exp (v₁ • F i)) := by
    simp [dwellActive, v₁, v₂, τ, mul_sub, Matrix.mul_assoc]
  rw [heq_sub]
  calc ‖R i * _‖ ≤ ‖R i‖ * ‖_‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ MR * (η' * M_int * (CF + η') + CF * M_int * η') :=
        mul_le_mul (hMR_bd i hi) hprod (norm_nonneg _) (by positivity)
    _ < η := hη'_small

/-! ### Main lower bound: `contactRate K V ≤ lowerLimit K` -/

private lemma quotientFast_norm_le {K : Set (Mode d)} {V : Factor d}
    (hInv : Factor.Invariant K V) {C : ℝ}
    (h : ∀ w : Word K, ‖V.induced hInv (Yword_mem_transferAlgebra w 0)‖ ≤ C) :
    ∀ T ∈ quotientFast K V, ‖T‖ ≤ C := by
  refine fun T hT => closure_minimal (t := {T : V.Op | ‖T‖ ≤ C}) ?_
    (isClosed_le (Factor.factor_norm_continuous V) continuous_const) hT
  rintro _ ⟨w, hw⟩
  have heq := Factor.induces_unique hw (Factor.induces_induced hInv (Yword_mem_transferAlgebra w 0))
  rw [heq]; exact h w

private lemma approx_window_word {K : Set (Mode d)} {V : Factor d}
    (hInv : Factor.Invariant K V)
    {K₀ : ℝ} (hK₀ : 1 ≤ K₀)
    (hexp_act : ∀ (aw : List (ActiveDwell K)), (∀ a ∈ aw, a.Valid) → ∀ z : ℝ,
      let S := activeTotal aw
      let t := |z| * S
      let Pz := V.induced hInv (activeProduct_mem_transferAlgebra aw z)
      let P0 := V.induced hInv (activeProduct_mem_transferAlgebra aw 0)
      let D0 := V.induced hInv (activeDeriv_mem_transferAlgebra aw)
      ‖Pz‖ ≤ K₀ * Real.exp (K₀ * t) ∧
      ‖D0‖ ≤ K₀ ^ 2 * S ∧
      ‖Pz - P0‖ ≤ K₀ ^ 2 * t * Real.exp (K₀ * t) ∧
      ‖Pz - P0 - z • D0‖ ≤ K₀ ^ 3 * t ^ 2 * Real.exp (K₀ * t))
    {α : Type*} (netW : α → Word K)
    {ε₀ h Δ δ_H η₁ Tnet_max : ℝ} (hε₀ : 0 < ε₀) (hh0 : 0 < h) (hh1 : h < 1)
    (hΔ_eq : Δ = h / ε₀) (hη₁ : 0 < η₁) (hη₁_half : η₁ ≤ 1 / 2)
    (hεt_half : ε₀ * (2 * Tnet_max + 4 * (Real.sqrt ε₀)⁻¹) < (1 - h) / 2)
    (hεt_lt : ε₀ * (2 * Tnet_max + 4 * (Real.sqrt ε₀)⁻¹) < δ_H)
    (hcut_spec : ∀ i ∈ K, ∀ (s t₁ t₂ : ℝ), 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ s → ε₀ * (t₂ - t₁) ≤ 1 →
      let s' := min (s - t₂) (Real.sqrt ε₀)⁻¹ + (t₂ - t₁) + min t₁ (Real.sqrt ε₀)⁻¹
      ‖R i * exp (s' • (F i + ε₀ • G i)) - dwellActive i s t₁ t₂ ε₀‖ < η₁ ∧
      |ε₀ * (s' - (t₂ - t₁))| ≤ 2 * Real.sqrt ε₀)
    (hnet_approx : ∀ u₀ : Word K, ∃ t : α,
      ‖V.induced hInv (Yword_mem_transferAlgebra (netW t) ε₀) -
        V.induced hInv (Yword_mem_transferAlgebra u₀ 0)‖ ≤ 2 * η₁ ∧
      duration (netW t) ≤ Tnet_max)
    (wm : Word K) (j : ℕ) (hjb : ((j : ℝ) + 1) * Δ ≤ duration wm) :
    let CV := K₀ * Real.exp K₀
    let Xj := V.induced hInv (activeProduct_mem_transferAlgebra (restrictWord wm (j * Δ) ((j + 1) * Δ)) ε₀)
    ∃ w_app : Word K, ε₀ * duration w_app ≤ 1 ∧
      h ≤ ε₀ * duration w_app ∧
      ε₀ * duration w_app ≤ h + δ_H ∧
      ‖Xj - V.induced hInv (Yword_mem_transferAlgebra w_app ε₀)‖ ≤ 8 * η₁ * (CV + 1) ^ 4 := by
  let _ := Factor.factorNormedSpace V
  let _ : NormedRing V.Op := ContinuousLinearMap.toNormedRing
  let _ : NormedSpace ℝ V.Op := ContinuousLinearMap.toNormedSpace
  let CV := K₀ * Real.exp K₀
  let Xj := V.induced hInv (activeProduct_mem_transferAlgebra (restrictWord wm (j * Δ) ((j + 1) * Δ)) ε₀)
  have hΔ_pos : 0 < Δ := hΔ_eq ▸ div_pos hh0 hε₀
  have hεΔ : ε₀ * Δ = h := by rw [hΔ_eq]; exact mul_div_cancel₀ _ hε₀.ne'
  have hexp : ∀ (w' : Word K) (z : ℝ),
      ‖V.induced hInv (Yword_mem_transferAlgebra w' z)‖ ≤ K₀ * Real.exp (K₀ * (|z| * duration w')) := fun w' z => by
    have hv : ∀ a ∈ wordToActive w', a.Valid := by
      intro a ha; rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
      exact ⟨le_rfl, b.2.property.le, le_rfl⟩
    have hact := (hexp_act (wordToActive w') hv z).1
    have hEq : V.induced hInv (activeProduct_mem_transferAlgebra (wordToActive w') z) =
        V.induced hInv (Yword_mem_transferAlgebra w' z) :=
      Factor.induces_unique (Factor.induces_induced hInv _) (by
        rw [activeProduct_wordToActive]; exact Factor.induces_induced hInv _)
    rw [hEq, activeTotal_wordToActive] at hact; exact hact
  have hCV_bd : ∀ w' : Word K, ‖V.induced hInv (Yword_mem_transferAlgebra w' 0)‖ ≤ CV := fun w' => by
    have hb' := hexp w' 0
    simp only [abs_zero, zero_mul, mul_zero, Real.exp_zero, mul_one] at hb'
    have h1 : K₀ ≤ K₀ * Real.exp K₀ :=
      (mul_one K₀).symm.trans_le (mul_le_mul_of_nonneg_left
        (Real.one_le_exp (zero_le_one.trans hK₀)) (zero_le_one.trans hK₀))
    exact hb'.trans h1
  have hsqrt_nn : 0 ≤ (Real.sqrt (ε₀))⁻¹ := inv_nonneg.mpr (Real.sqrt_pos.mpr (hε₀)).le
  have hind_append : ∀ (u v : Word K),
      V.induced hInv (Yword_mem_transferAlgebra (u ++ v) (ε₀)) =
        V.induced hInv (Yword_mem_transferAlgebra v (ε₀)) *
        V.induced hInv (Yword_mem_transferAlgebra u (ε₀)) := fun u v =>
    Factor.induces_unique (Factor.induces_induced hInv _) (by
      rw [Yword, product_append]
      exact Factor.induces_mul (Factor.induces_induced hInv _) (Factor.induces_induced hInv _))
  rcases activeProduct_restrictWord_decomp (wm) (a := (j : ℝ) * Δ) (b := ((j : ℝ) + 1) * Δ)
      (by positivity) (by linarith) hjb (ε₀) with
    ⟨pre, suf, d₁, t₁, t₂, ht1, h12, ht2, hlen, hdecomp⟩ |
    ⟨pre, mid, suf, d₁, d₂, t₁, t₂, ht1, h1s, ht2p, ht2le, hlen, hdecomp⟩
  · -- Case 1: single cut dwell
    obtain ⟨tp, htp_e, htp_d⟩ := hnet_approx pre
    obtain ⟨ts, hts_e, hts_d⟩ := hnet_approx suf
    let s' := min (d₁.2.val - t₂) (Real.sqrt (ε₀))⁻¹ + (t₂ - t₁) + min t₁ (Real.sqrt (ε₀))⁻¹
    have hs'_pos : 0 < s' := by
      have : 0 ≤ min (d₁.2.val - t₂) (Real.sqrt (ε₀))⁻¹ := le_min (sub_nonneg.mpr ht2) hsqrt_nn
      have : 0 ≤ min t₁ (Real.sqrt (ε₀))⁻¹ := le_min ht1 hsqrt_nn
      linarith
    have hphys_len : ε₀ * (t₂ - t₁) ≤ 1 := by
      have : (j + 1) * Δ - j * Δ = Δ := by ring
      rw [hlen, this, hεΔ]; exact hh1.le
    obtain ⟨hcut_e, hcut_l⟩ := hcut_spec d₁.1.val d₁.1.property
      d₁.2.val t₁ t₂ ht1 h12.le ht2 hphys_len
    let d₁' : K × Set.Ioi (0 : ℝ) := (d₁.1, ⟨s', hs'_pos⟩)
    let w_app := netW tp ++ [d₁'] ++ netW ts
    have hdur_app : ε₀ * duration w_app ≤ h + ε₀ * (2 * Tnet_max + 4 * (Real.sqrt (ε₀))⁻¹) := by
      have hlen_eq : ε₀ * (t₂ - t₁) = h := by
        rw [hlen, show (j + 1) * Δ - j * Δ = Δ by ring, hεΔ]
      have hdiff_s' : ε₀ * (s' - (t₂ - t₁)) ≤ 2 * Real.sqrt (ε₀) :=
        (le_abs_self _).trans hcut_l
      have hsq_eq : 2 * Real.sqrt (ε₀) = ε₀ * (2 * (Real.sqrt (ε₀))⁻¹) := by
        have hsq := Real.mul_self_sqrt (hε₀).le
        have hp := (Real.sqrt_pos.mpr (hε₀)).ne'
        calc 2 * Real.sqrt (ε₀)
            = 2 * (Real.sqrt (ε₀) * Real.sqrt (ε₀) * (Real.sqrt (ε₀))⁻¹) := by
              rw [mul_inv_cancel_right₀ hp]
          _ = ε₀ * (2 * (Real.sqrt (ε₀))⁻¹) := by rw [hsq]; ring
      simp only [w_app, duration_append, duration_cons, duration_nil, add_zero, d₁']
      have h1 : ε₀ * (duration (netW tp) + s' + duration (netW ts)) =
          ε₀ * (t₂ - t₁) + ε₀ * (s' - (t₂ - t₁)) + ε₀ * (duration (netW tp) + duration (netW ts)) := by ring
      rw [h1, hlen_eq]
      have h2 : ε₀ * (duration (netW tp) + duration (netW ts)) ≤ ε₀ * (2 * Tnet_max) :=
        mul_le_mul_of_nonneg_left (by linarith only [htp_d, hts_d]) (hε₀).le
      rw [hsq_eq] at hdiff_s'
      have h3 : 0 ≤ ε₀ * (2 * (Real.sqrt (ε₀))⁻¹) :=
        mul_nonneg (hε₀).le (mul_nonneg (by norm_num) hsqrt_nn)
      linarith only [hdiff_s', h2, h3]
    refine ⟨w_app, by linarith only [hdur_app, hεt_half, hh1], ?_,
      by linarith only [hdur_app, hεt_lt], ?_⟩
    · have hlen_eq : ε₀ * (t₂ - t₁) = h := by
        rw [hlen, show (j + 1) * Δ - j * Δ = Δ by ring, hεΔ]
      have hs'_ge : t₂ - t₁ ≤ s' := by
        have h1' : 0 ≤ min (d₁.2.val - t₂) (Real.sqrt (ε₀))⁻¹ := le_min (sub_nonneg.mpr ht2) hsqrt_nn
        have h2' : 0 ≤ min t₁ (Real.sqrt (ε₀))⁻¹ := le_min ht1 hsqrt_nn
        linarith only [h1', h2']
      simp only [w_app, duration_append, duration_cons, duration_nil, add_zero, d₁']
      have hd_ge : t₂ - t₁ ≤ duration (netW tp) + s' + duration (netW ts) := by
        linarith only [hs'_ge, duration_nonneg (netW tp), duration_nonneg (netW ts)]
      calc h = ε₀ * (t₂ - t₁) := hlen_eq.symm
        _ ≤ ε₀ * (duration (netW tp) + s' + duration (netW ts)) :=
            mul_le_mul_of_nonneg_left hd_ge (hε₀).le
    -- 3-factor telescoping error bound `≤ 8 * η₁ * (CV + 1)^4`
    let A₁ := V.induced hInv (Yword_mem_transferAlgebra suf 0)
    let A₂ := V.induced hInv (dwellActive_mem_transferAlgebra d₁.1.property d₁.2.val t₁ t₂ (ε₀))
    let A₃ := V.induced hInv (Yword_mem_transferAlgebra pre 0)
    let B₁ := V.induced hInv (Yword_mem_transferAlgebra (netW ts) (ε₀))
    let B₂ := V.induced hInv (Yword_mem_transferAlgebra [d₁'] (ε₀))
    let B₃ := V.induced hInv (Yword_mem_transferAlgebra (netW tp) (ε₀))
    have hX_eq : Xj = A₁ * A₂ * A₃ :=
      Factor.induces_unique (Factor.induces_induced hInv _) (by
        rw [hdecomp]
        exact Factor.induces_mul (Factor.induces_mul (Factor.induces_induced hInv _)
          (Factor.induces_induced hInv _)) (Factor.induces_induced hInv _))
    have hW_eq : V.induced hInv (Yword_mem_transferAlgebra w_app (ε₀)) = B₁ * B₂ * B₃ := by
      calc V.induced hInv (Yword_mem_transferAlgebra w_app (ε₀))
          = B₁ * V.induced hInv (Yword_mem_transferAlgebra (netW tp ++ [d₁']) (ε₀)) :=
            hind_append (netW tp ++ [d₁']) (netW ts)
        _ = B₁ * (B₂ * B₃) := congrArg (B₁ * ·) (hind_append (netW tp) [d₁'])
        _ = B₁ * B₂ * B₃ := by ext v; rfl
    have hB₂_sub : ‖A₂ - B₂‖ ≤ η₁ := by
      have hsub : B₂ - A₂ = V.induced hInv (Yword_mem_transferAlgebra [d₁'] (ε₀)) -
          V.induced hInv (dwellActive_mem_transferAlgebra d₁.1.property d₁.2.val t₁ t₂ (ε₀)) := rfl
      have hle : ‖B₂ - A₂‖ ≤
          ‖Yword [d₁'] (ε₀) - dwellActive d₁.1.val d₁.2.val t₁ t₂ (ε₀)‖ :=
        Factor.norm_le_of_induces (Factor.induces_sub
          (Factor.induces_induced hInv (Yword_mem_transferAlgebra [d₁'] (ε₀)))
          (Factor.induces_induced hInv (dwellActive_mem_transferAlgebra d₁.1.property d₁.2.val t₁ t₂ (ε₀))))
      have hmat : ‖Yword [d₁'] (ε₀) - dwellActive d₁.1.val d₁.2.val t₁ t₂ (ε₀)‖ ≤ η₁ := by
        simpa [Yword, product_singleton, d₁'] using hcut_e.le
      rw [norm_sub_rev]
      exact hle.trans hmat
    have hA₁_n : ‖A₁‖ ≤ CV := hCV_bd suf
    have hA₃_n : ‖A₃‖ ≤ CV := hCV_bd pre
    have hB₁_n : ‖B₁‖ ≤ CV + 1 := by
      have h1 := norm_add_le (B₁ - A₁) A₁; rw [sub_add_cancel] at h1
      have hη1_le : η₁ ≤ 1 / 2 := hη₁_half
      linarith only [h1, hts_e, hA₁_n, hη1_le]
    have hB₃_n : ‖B₃‖ ≤ CV + 1 := by
      have h1 := norm_add_le (B₃ - A₃) A₃; rw [sub_add_cancel] at h1
      have hη1_le : η₁ ≤ 1 / 2 := hη₁_half
      linarith only [h1, htp_e, hA₃_n, hη1_le]
    have hA₂_n : ‖A₂‖ ≤ CV := by
      -- Single active dwell is bounded by K₀ * exp (K₀ * 1) = CV!
      have hv1 : ∀ a ∈ ([(d₁.1, d₁.2, t₁, t₂)] : List (ActiveDwell K)), a.Valid := by
        intro a ha; rw [List.mem_singleton.mp ha]; exact ⟨ht1, h12.le, ht2⟩
      have hb' := (hexp_act [(d₁.1, d₁.2, t₁, t₂)] hv1 (ε₀)).1
      have hEq : V.induced hInv (activeProduct_mem_transferAlgebra [(d₁.1, d₁.2, t₁, t₂)] (ε₀)) = A₂ :=
        Factor.induces_unique (Factor.induces_induced hInv _) (by
          have hmat : activeProduct [(d₁.1, d₁.2, t₁, t₂)] (ε₀) =
              dwellActive d₁.1.val d₁.2.val t₁ t₂ (ε₀) := by simp [activeProduct]
          rw [hmat]; exact Factor.induces_induced hInv _)
      rw [hEq, abs_of_pos (hε₀)] at hb'
      have ht' : ε₀ * activeTotal [(d₁.1, d₁.2, t₁, t₂)] ≤ 1 := by
        simpa [activeTotal, ActiveDwell.activeLen] using hphys_len
      refine hb'.trans ?_
      have he : Real.exp (K₀ * (ε₀ * activeTotal [(d₁.1, d₁.2, t₁, t₂)])) ≤ Real.exp K₀ :=
        Real.exp_le_exp.mpr (by nlinarith only [hK₀, ht'])
      exact mul_le_mul_of_nonneg_left he (zero_le_one.trans hK₀)
    change ‖Xj - V.induced hInv (Yword_mem_transferAlgebra w_app ε₀)‖ ≤ 8 * η₁ * (CV + 1) ^ 4
    rw [hX_eq, hW_eq]
    have htel : A₁ * A₂ * A₃ - B₁ * B₂ * B₃ =
        (A₁ - B₁) * A₂ * A₃ + B₁ * (A₂ - B₂) * A₃ + B₁ * B₂ * (A₃ - B₃) := by
      simp [mul_sub, sub_mul, mul_assoc]
    have hB₂_n : ‖B₂‖ ≤ CV + 1 := by
      have h1 := norm_add_le (B₂ - A₂) A₂; rw [sub_add_cancel, norm_sub_rev] at h1
      have hη1_le : η₁ ≤ 1 / 2 := hη₁_half
      linarith only [h1, hB₂_sub, hA₂_n, hη1_le]
    rw [htel]
    have ht1' : ‖(A₁ - B₁) * A₂ * A₃‖ ≤ 2 * η₁ * CV ^ 2 := by
      calc _ ≤ ‖A₁ - B₁‖ * ‖A₂‖ * ‖A₃‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (2 * η₁) * CV * CV := by rw [norm_sub_rev]; gcongr
        _ = 2 * η₁ * CV ^ 2 := by ring
    have ht2' : ‖B₁ * (A₂ - B₂) * A₃‖ ≤ η₁ * (CV + 1) * CV := by
      calc _ ≤ ‖B₁‖ * ‖A₂ - B₂‖ * ‖A₃‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (CV + 1) * η₁ * CV := by gcongr
        _ = η₁ * (CV + 1) * CV := by ring
    have ht3' : ‖B₁ * B₂ * (A₃ - B₃)‖ ≤ 2 * η₁ * (CV + 1) ^ 2 := by
      calc _ ≤ ‖B₁‖ * ‖B₂‖ * ‖A₃ - B₃‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (CV + 1) * (CV + 1) * (2 * η₁) := by rw [norm_sub_rev]; gcongr
        _ = 2 * η₁ * (CV + 1) ^ 2 := by ring
    have hsum_t := (norm_add_le ((A₁ - B₁) * A₂ * A₃ + B₁ * (A₂ - B₂) * A₃)
      (B₁ * B₂ * (A₃ - B₃))).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hCV_nn : 0 ≤ CV := by positivity
    have hCV1 : 1 ≤ CV + 1 := by linarith only [hCV_nn]
    have hsum_le : ‖(A₁ - B₁) * A₂ * A₃ + B₁ * (A₂ - B₂) * A₃ + B₁ * B₂ * (A₃ - B₃)‖ ≤
        2 * η₁ * CV ^ 2 + η₁ * (CV + 1) * CV + 2 * η₁ * (CV + 1) ^ 2 := by
      linarith only [hsum_t, ht1', ht2', ht3']
    have hsq_le : CV ^ 2 ≤ (CV + 1) ^ 2 :=
      pow_le_pow_left₀ hCV_nn (by linarith only []) 2
    have hprod_le : (CV + 1) * CV ≤ (CV + 1) ^ 2 := by
      nlinarith only [hCV_nn]
    have hpow_le : (CV + 1) ^ 2 ≤ (CV + 1) ^ 4 :=
      pow_le_pow_right₀ hCV1 (by decide : 2 ≤ 4)
    have hmid : 2 * η₁ * CV ^ 2 + η₁ * (CV + 1) * CV + 2 * η₁ * (CV + 1) ^ 2 ≤
        5 * η₁ * (CV + 1) ^ 2 := by
      nlinarith only [hη₁.le, hsq_le, hprod_le]
    nlinarith only [hsum_le, hmid, hη₁.le, hpow_le]
  · -- Case 2: two cut dwells + interior word `mid`
    obtain ⟨tp, htp_e, htp_d⟩ := hnet_approx pre
    obtain ⟨ts, hts_e, hts_d⟩ := hnet_approx suf
    let s₁' := min (d₁.2.val - d₁.2.val) (Real.sqrt (ε₀))⁻¹ + (d₁.2.val - t₁) + min t₁ (Real.sqrt (ε₀))⁻¹
    let s₂' := min (d₂.2.val - t₂) (Real.sqrt (ε₀))⁻¹ + (t₂ - 0) + min 0 (Real.sqrt (ε₀))⁻¹
    have hs1_eq : s₁' = (d₁.2.val - t₁) + min t₁ (Real.sqrt (ε₀))⁻¹ := by
      simp only [s₁', sub_self, min_eq_left hsqrt_nn, zero_add]
    have hs2_eq : s₂' = min (d₂.2.val - t₂) (Real.sqrt (ε₀))⁻¹ + t₂ := by
      simp only [s₂', sub_zero, min_eq_left hsqrt_nn, add_zero]
    have hs₁'_pos : 0 < s₁' := by
      have hm1 : 0 ≤ min t₁ (Real.sqrt (ε₀))⁻¹ := le_min ht1 hsqrt_nn
      rw [hs1_eq]; linarith only [h1s, hm1]
    have hs₂'_pos : 0 < s₂' := by
      have hm2 : 0 ≤ min (d₂.2.val - t₂) (Real.sqrt (ε₀))⁻¹ := le_min (sub_nonneg.mpr ht2le) hsqrt_nn
      rw [hs2_eq]; linarith only [ht2p, hm2]
    have htot_h : (d₁.2.val - t₁) + duration mid + t₂ = Δ := by
      rw [hlen]; ring
    have hε_h : ε₀ * Δ = h := hεΔ
    have hphys_tot : ε₀ * ((d₁.2.val - t₁) + duration mid + t₂) ≤ 1 := by
      rw [htot_h, hε_h]; exact hh1.le
    have hphys₁ : ε₀ * (d₁.2.val - t₁) ≤ 1 := by
      have h1 : 0 ≤ ε₀ * duration mid := mul_nonneg (hε₀).le (duration_nonneg mid)
      have h2 : 0 ≤ ε₀ * t₂ := mul_nonneg (hε₀).le ht2p.le
      linarith only [hphys_tot, h1, h2]
    have hphys₂ : ε₀ * (t₂ - 0) ≤ 1 := by
      have h1 : 0 ≤ ε₀ * (d₁.2.val - t₁) := mul_nonneg (hε₀).le (sub_nonneg.mpr h1s.le)
      have h2 : 0 ≤ ε₀ * duration mid := mul_nonneg (hε₀).le (duration_nonneg mid)
      rw [sub_zero]; linarith only [hphys_tot, h1, h2]
    have hphys_mid : ε₀ * duration mid ≤ 1 := by
      have h1 : 0 ≤ ε₀ * (d₁.2.val - t₁) := mul_nonneg (hε₀).le (sub_nonneg.mpr h1s.le)
      have h2 : 0 ≤ ε₀ * t₂ := mul_nonneg (hε₀).le ht2p.le
      linarith only [hphys_tot, h1, h2]
    obtain ⟨hcut₁, hcutl₁⟩ := hcut_spec d₁.1.val d₁.1.property
      d₁.2.val t₁ d₁.2.val ht1 h1s.le le_rfl hphys₁
    obtain ⟨hcut₂, hcutl₂⟩ := hcut_spec d₂.1.val d₂.1.property
      d₂.2.val 0 t₂ le_rfl ht2p.le ht2le hphys₂
    let d₁' : K × Set.Ioi (0 : ℝ) := (d₁.1, ⟨s₁', hs₁'_pos⟩)
    let d₂' : K × Set.Ioi (0 : ℝ) := (d₂.1, ⟨s₂', hs₂'_pos⟩)
    let w_app := netW tp ++ [d₁'] ++ mid ++ [d₂'] ++ netW ts
    have hdur_app : ε₀ * duration w_app ≤ h + ε₀ * (2 * Tnet_max + 4 * (Real.sqrt (ε₀))⁻¹) := by
      have hl1 : ε₀ * (s₁' - (d₁.2.val - t₁)) ≤ 2 * Real.sqrt (ε₀) := (le_abs_self _).trans hcutl₁
      have hl2 : ε₀ * (s₂' - t₂) ≤ 2 * Real.sqrt (ε₀) := by
        have := (le_abs_self _).trans hcutl₂; simpa [hs2_eq] using this
      have hsq_eq : 4 * Real.sqrt (ε₀) = ε₀ * (4 * (Real.sqrt (ε₀))⁻¹) := by
        have hsq := Real.mul_self_sqrt (hε₀).le
        have hp := (Real.sqrt_pos.mpr (hε₀)).ne'
        calc 4 * Real.sqrt (ε₀)
            = 4 * (Real.sqrt (ε₀) * Real.sqrt (ε₀) * (Real.sqrt (ε₀))⁻¹) := by
              rw [mul_inv_cancel_right₀ hp]
          _ = ε₀ * (4 * (Real.sqrt (ε₀))⁻¹) := by rw [hsq]; ring
      simp only [w_app, duration_append, duration_cons, duration_nil, add_zero, d₁', d₂']
      have hre : ε₀ * (duration (netW tp) + s₁' + duration mid + s₂' + duration (netW ts)) =
          ε₀ * ((d₁.2.val - t₁) + duration mid + t₂) +
          ε₀ * (s₁' - (d₁.2.val - t₁)) + ε₀ * (s₂' - t₂) +
          ε₀ * (duration (netW tp) + duration (netW ts)) := by ring
      rw [hre, htot_h, hε_h]
      have hnet_sum : ε₀ * (duration (netW tp) + duration (netW ts)) ≤ ε₀ * (2 * Tnet_max) :=
        mul_le_mul_of_nonneg_left (by linarith only [htp_d, hts_d]) (hε₀).le
      linarith only [hl1, hl2, hnet_sum, hsq_eq]
    refine ⟨w_app, by linarith only [hdur_app, hεt_half, hh1], ?_,
      by linarith only [hdur_app, hεt_lt], ?_⟩
    · have hs1_ge : d₁.2.val - t₁ ≤ s₁' := by
        have : 0 ≤ min t₁ (Real.sqrt (ε₀))⁻¹ := le_min ht1 hsqrt_nn
        simp only [s₁', sub_self, min_eq_left hsqrt_nn, zero_add]; linarith
      have hs2_ge : t₂ ≤ s₂' := by
        have : 0 ≤ min (d₂.2.val - t₂) (Real.sqrt (ε₀))⁻¹ := le_min (sub_nonneg.mpr ht2le) hsqrt_nn
        simp only [s₂', sub_zero, min_eq_left hsqrt_nn, add_zero]; linarith
      simp only [w_app, duration_append, duration_cons, duration_nil, add_zero, d₁', d₂']
      have hd_ge : Δ ≤ duration (netW tp) + s₁' + duration mid + s₂' + duration (netW ts) := by
        linarith only [hs1_ge, hs2_ge, htot_h, duration_nonneg (netW tp), duration_nonneg (netW ts)]
      calc h = ε₀ * Δ := hε_h.symm
        _ ≤ ε₀ * (duration (netW tp) + s₁' + duration mid + s₂' + duration (netW ts)) :=
            mul_le_mul_of_nonneg_left hd_ge (hε₀).le
    -- 5-factor telescoping error bound `≤ 8 * η₁ * (CV + 1)^4`
    let A₁ := V.induced hInv (Yword_mem_transferAlgebra suf 0)
    let A₂ := V.induced hInv (dwellActive_mem_transferAlgebra d₂.1.property d₂.2.val 0 t₂ (ε₀))
    let A₃ := V.induced hInv (Yword_mem_transferAlgebra mid (ε₀))
    let A₄ := V.induced hInv (dwellActive_mem_transferAlgebra d₁.1.property d₁.2.val t₁ d₁.2.val (ε₀))
    let A₅ := V.induced hInv (Yword_mem_transferAlgebra pre 0)
    let B₁ := V.induced hInv (Yword_mem_transferAlgebra (netW ts) (ε₀))
    let B₂ := V.induced hInv (Yword_mem_transferAlgebra [d₂'] (ε₀))
    let B₄ := V.induced hInv (Yword_mem_transferAlgebra [d₁'] (ε₀))
    let B₅ := V.induced hInv (Yword_mem_transferAlgebra (netW tp) (ε₀))
    have hX_eq : Xj = A₁ * A₂ * A₃ * A₄ * A₅ :=
      Factor.induces_unique (Factor.induces_induced hInv _) (by
        rw [hdecomp]
        exact Factor.induces_mul (Factor.induces_mul (Factor.induces_mul
          (Factor.induces_mul (Factor.induces_induced hInv _) (Factor.induces_induced hInv _))
          (Factor.induces_induced hInv _)) (Factor.induces_induced hInv _))
          (Factor.induces_induced hInv _))
    have hW_eq : V.induced hInv (Yword_mem_transferAlgebra w_app (ε₀)) = B₁ * B₂ * A₃ * B₄ * B₅ := by
      calc V.induced hInv (Yword_mem_transferAlgebra w_app (ε₀))
          = B₁ * V.induced hInv (Yword_mem_transferAlgebra (netW tp ++ [d₁'] ++ mid ++ [d₂']) (ε₀)) :=
            hind_append _ (netW ts)
        _ = B₁ * (B₂ * V.induced hInv (Yword_mem_transferAlgebra (netW tp ++ [d₁'] ++ mid) (ε₀))) :=
            congrArg (B₁ * ·) (hind_append _ [d₂'])
        _ = B₁ * (B₂ * (A₃ * V.induced hInv (Yword_mem_transferAlgebra (netW tp ++ [d₁']) (ε₀)))) :=
            congrArg (fun X => B₁ * (B₂ * X)) (hind_append _ mid)
        _ = B₁ * (B₂ * (A₃ * (B₄ * B₅))) :=
            congrArg (fun X => B₁ * (B₂ * (A₃ * X))) (hind_append (netW tp) [d₁'])
        _ = B₁ * B₂ * A₃ * B₄ * B₅ := by ext v; rfl
    have hA₁_n : ‖A₁‖ ≤ CV := hCV_bd suf
    have hA₅_n : ‖A₅‖ ≤ CV := hCV_bd pre
    have hA₃_n : ‖A₃‖ ≤ CV := by
      have hb' := hexp mid (ε₀); rw [abs_of_pos (hε₀)] at hb'
      exact hb'.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hphys_mid
          (zero_le_one.trans hK₀)).trans_eq (mul_one K₀)))
        (zero_le_one.trans hK₀))
    have hA₂_n : ‖A₂‖ ≤ CV := by
      have hv2 : ∀ a ∈ ([(d₂.1, d₂.2, 0, t₂)] : List (ActiveDwell K)), a.Valid := by
        intro a ha; rw [List.mem_singleton.mp ha]; exact ⟨le_rfl, ht2p.le, ht2le⟩
      have hb' := (hexp_act [(d₂.1, d₂.2, 0, t₂)] hv2 (ε₀)).1
      have hEq : V.induced hInv (activeProduct_mem_transferAlgebra [(d₂.1, d₂.2, 0, t₂)] (ε₀)) = A₂ :=
        Factor.induces_unique (Factor.induces_induced hInv _) (by
          have hmat : activeProduct [(d₂.1, d₂.2, 0, t₂)] (ε₀) =
              dwellActive d₂.1.val d₂.2.val 0 t₂ (ε₀) := by simp [activeProduct]
          rw [hmat]; exact Factor.induces_induced hInv _)
      rw [hEq, abs_of_pos (hε₀)] at hb'
      have ht' : ε₀ * activeTotal [(d₂.1, d₂.2, 0, t₂)] ≤ 1 := by
        simpa [activeTotal, ActiveDwell.activeLen] using hphys₂
      refine hb'.trans ?_
      have he : Real.exp (K₀ * (ε₀ * activeTotal [(d₂.1, d₂.2, 0, t₂)])) ≤ Real.exp K₀ :=
        Real.exp_le_exp.mpr (by nlinarith only [hK₀, ht'])
      exact mul_le_mul_of_nonneg_left he (zero_le_one.trans hK₀)
    have hA₄_n : ‖A₄‖ ≤ CV := by
      have hv4 : ∀ a ∈ ([(d₁.1, d₁.2, t₁, d₁.2.val)] : List (ActiveDwell K)), a.Valid := by
        intro a ha; rw [List.mem_singleton.mp ha]; exact ⟨ht1, h1s.le, le_rfl⟩
      have hb' := (hexp_act [(d₁.1, d₁.2, t₁, d₁.2.val)] hv4 (ε₀)).1
      have hEq : V.induced hInv (activeProduct_mem_transferAlgebra [(d₁.1, d₁.2, t₁, d₁.2.val)] (ε₀)) = A₄ :=
        Factor.induces_unique (Factor.induces_induced hInv _) (by
          have hmat : activeProduct [(d₁.1, d₁.2, t₁, d₁.2.val)] (ε₀) =
              dwellActive d₁.1.val d₁.2.val t₁ d₁.2.val (ε₀) := by simp [activeProduct]
          rw [hmat]; exact Factor.induces_induced hInv _)
      rw [hEq, abs_of_pos (hε₀)] at hb'
      have ht' : ε₀ * activeTotal [(d₁.1, d₁.2, t₁, d₁.2.val)] ≤ 1 := by
        simpa [activeTotal, ActiveDwell.activeLen] using hphys₁
      refine hb'.trans ?_
      have he : Real.exp (K₀ * (ε₀ * activeTotal [(d₁.1, d₁.2, t₁, d₁.2.val)])) ≤ Real.exp K₀ :=
        Real.exp_le_exp.mpr (by nlinarith only [hK₀, ht'])
      exact mul_le_mul_of_nonneg_left he (zero_le_one.trans hK₀)
    have hB₂_e : ‖A₂ - B₂‖ ≤ η₁ := by
      have hle : ‖B₂ - A₂‖ ≤ ‖Yword [d₂'] (ε₀) - dwellActive d₂.1.val d₂.2.val 0 t₂ (ε₀)‖ :=
        Factor.norm_le_of_induces (Factor.induces_sub
          (Factor.induces_induced hInv (Yword_mem_transferAlgebra [d₂'] (ε₀)))
          (Factor.induces_induced hInv (dwellActive_mem_transferAlgebra d₂.1.property d₂.2.val 0 t₂ (ε₀))))
      have hmat : Yword [d₂'] (ε₀) =
          R d₂.1.val * exp (s₂' • (F d₂.1.val + ε₀ • G d₂.1.val)) := by
        simp [Yword, product_singleton, d₂']
      rw [norm_sub_rev]
      refine hle.trans ?_
      rw [hmat]
      exact hcut₂.le
    have hB₄_e : ‖A₄ - B₄‖ ≤ η₁ := by
      have hle : ‖B₄ - A₄‖ ≤ ‖Yword [d₁'] (ε₀) - dwellActive d₁.1.val d₁.2.val t₁ d₁.2.val (ε₀)‖ :=
        Factor.norm_le_of_induces (Factor.induces_sub
          (Factor.induces_induced hInv (Yword_mem_transferAlgebra [d₁'] (ε₀)))
          (Factor.induces_induced hInv (dwellActive_mem_transferAlgebra d₁.1.property d₁.2.val t₁ d₁.2.val (ε₀))))
      have hmat : Yword [d₁'] (ε₀) =
          R d₁.1.val * exp (s₁' • (F d₁.1.val + ε₀ • G d₁.1.val)) := by
        simp [Yword, product_singleton, d₁']
      rw [norm_sub_rev]
      refine hle.trans ?_
      rw [hmat]
      exact hcut₁.le
    have hη1_le : η₁ ≤ 1 / 2 := hη₁_half
    have hB₁_n : ‖B₁‖ ≤ CV + 1 := by
      have h1 := norm_add_le (B₁ - A₁) A₁; rw [sub_add_cancel] at h1
      linarith only [h1, hts_e, hA₁_n, hη1_le]
    have hB₂_n : ‖B₂‖ ≤ CV + 1 := by
      have h1 := norm_add_le (B₂ - A₂) A₂; rw [sub_add_cancel, norm_sub_rev] at h1
      linarith only [h1, hB₂_e, hA₂_n, hη1_le]
    have hB₄_n : ‖B₄‖ ≤ CV + 1 := by
      have h1 := norm_add_le (B₄ - A₄) A₄; rw [sub_add_cancel, norm_sub_rev] at h1
      linarith only [h1, hB₄_e, hA₄_n, hη1_le]
    change ‖Xj - V.induced hInv (Yword_mem_transferAlgebra w_app ε₀)‖ ≤ 8 * η₁ * (CV + 1) ^ 4
    rw [hX_eq, hW_eq]
    have htel : A₁ * A₂ * A₃ * A₄ * A₅ - B₁ * B₂ * A₃ * B₄ * B₅ =
        (A₁ - B₁) * (A₂ * A₃ * A₄ * A₅) +
        (B₁ * (A₂ - B₂)) * (A₃ * A₄ * A₅) +
        (B₁ * B₂ * A₃) * (A₄ - B₄) * A₅ +
        (B₁ * B₂ * A₃ * B₄) * (A₅ - B₅) := by
      simp [mul_sub, sub_mul, mul_assoc]
    rw [htel]
    have hCV1 : 1 ≤ CV + 1 := by linarith only [show 0 ≤ CV by positivity]
    have hA₂_le : ‖A₂‖ ≤ CV + 1 := by linarith only [hA₂_n]
    have hA₃_le : ‖A₃‖ ≤ CV + 1 := by linarith only [hA₃_n]
    have hA₄_le : ‖A₄‖ ≤ CV + 1 := by linarith only [hA₄_n]
    have hA₅_le : ‖A₅‖ ≤ CV + 1 := by linarith only [hA₅_n]
    have hCV_p : 0 ≤ CV + 1 := by linarith only [hCV1]
    have hA₁B₁ : ‖A₁ - B₁‖ ≤ 2 * η₁ := by rw [norm_sub_rev]; exact hts_e
    have hA₅B₅ : ‖A₅ - B₅‖ ≤ 2 * η₁ := by rw [norm_sub_rev]; exact htp_e
    have hnm : ∀ (X Y : V.Op) (cX cY : ℝ), ‖X‖ ≤ cX → ‖Y‖ ≤ cY → 0 ≤ cX → ‖X * Y‖ ≤ cX * cY :=
      fun X Y cX cY hX hY hcX =>
        (norm_mul_le X Y).trans (mul_le_mul hX hY (norm_nonneg Y) hcX)
    have h1' : ‖(A₁ - B₁) * (A₂ * A₃ * A₄ * A₅)‖ ≤ 2 * η₁ * (CV + 1) ^ 4 := by
      have h45 := hnm A₄ A₅ (CV + 1) (CV + 1) hA₄_le hA₅_le hCV_p
      have h345 := hnm A₃ (A₄ * A₅) (CV + 1) _ hA₃_le h45 hCV_p
      have h2345 := hnm A₂ (A₃ * (A₄ * A₅)) (CV + 1) _ hA₂_le h345 hCV_p
      have hassoc : A₂ * A₃ * A₄ * A₅ = A₂ * (A₃ * (A₄ * A₅)) := by ext v; rfl
      rw [hassoc]
      exact (hnm (A₁ - B₁) _ (2 * η₁) _ hA₁B₁ h2345 (by linarith only [hη₁.le])).trans_eq (by ring)
    have h2' : ‖(B₁ * (A₂ - B₂)) * (A₃ * A₄ * A₅)‖ ≤ η₁ * (CV + 1) ^ 4 := by
      have hL := hnm B₁ (A₂ - B₂) (CV + 1) η₁ hB₁_n hB₂_e hCV_p
      have h45 := hnm A₄ A₅ (CV + 1) (CV + 1) hA₄_le hA₅_le hCV_p
      have h345 := hnm A₃ (A₄ * A₅) (CV + 1) _ hA₃_le h45 hCV_p
      have hassoc : A₃ * A₄ * A₅ = A₃ * (A₄ * A₅) := by ext v; rfl
      rw [hassoc]
      exact (hnm _ _ _ _ hL h345 (mul_nonneg hCV_p hη₁.le)).trans_eq (by ring)
    have h3' : ‖(B₁ * B₂ * A₃) * (A₄ - B₄) * A₅‖ ≤ η₁ * (CV + 1) ^ 4 := by
      have h12 := hnm B₁ B₂ (CV + 1) (CV + 1) hB₁_n hB₂_n hCV_p
      have h123 := hnm (B₁ * B₂) A₃ _ (CV + 1) h12 hA₃_le (mul_nonneg hCV_p hCV_p)
      have h1234 := hnm (B₁ * B₂ * A₃) (A₄ - B₄) _ η₁ h123 hB₄_e (by positivity)
      exact (hnm _ A₅ _ (CV + 1) h1234 hA₅_le (by positivity)).trans_eq (by ring)
    have h4' : ‖(B₁ * B₂ * A₃ * B₄) * (A₅ - B₅)‖ ≤ 2 * η₁ * (CV + 1) ^ 4 := by
      have h12 := hnm B₁ B₂ (CV + 1) (CV + 1) hB₁_n hB₂_n hCV_p
      have h123 := hnm (B₁ * B₂) A₃ _ (CV + 1) h12 hA₃_le (mul_nonneg hCV_p hCV_p)
      have h1234 := hnm (B₁ * B₂ * A₃) B₄ _ (CV + 1) h123 hB₄_n (by positivity)
      exact (hnm _ (A₅ - B₅) _ (2 * η₁) h1234 hA₅B₅ (by positivity)).trans_eq (by ring)
    have hs := (norm_add_le
      ((A₁ - B₁) * (A₂ * A₃ * A₄ * A₅) +
       (B₁ * (A₂ - B₂)) * (A₃ * A₄ * A₅) +
       (B₁ * B₂ * A₃) * (A₄ - B₄) * A₅)
      ((B₁ * B₂ * A₃ * B₄) * (A₅ - B₅))).trans
      (add_le_add
        ((norm_add_le
          ((A₁ - B₁) * (A₂ * A₃ * A₄ * A₅) + (B₁ * (A₂ - B₂)) * (A₃ * A₄ * A₅))
          ((B₁ * B₂ * A₃) * (A₄ - B₄) * A₅)).trans
          (add_le_add (norm_add_le _ _) le_rfl))
        le_rfl)
    have hpow : 0 ≤ (CV + 1) ^ 4 := pow_nonneg hCV_p 4
    nlinarith only [hs, h1', h2', h3', h4', hη₁.le, hpow]

private lemma contact_ineq_of_kuratowski_norm {K : Set (Mode d)} (hM : Model K) {V : Factor d}
    (hInv : Factor.Invariant K V) (hB : Bounded (quotientFast K V))
    {K₀ : ℝ} (hK₀ : 1 ≤ K₀)
    (hexp_act : ∀ (aw : List (ActiveDwell K)), (∀ a ∈ aw, a.Valid) → ∀ z : ℝ,
      let S := activeTotal aw
      let t := |z| * S
      let Pz := V.induced hInv (activeProduct_mem_transferAlgebra aw z)
      let P0 := V.induced hInv (activeProduct_mem_transferAlgebra aw 0)
      let D0 := V.induced hInv (activeDeriv_mem_transferAlgebra aw)
      ‖Pz‖ ≤ K₀ * Real.exp (K₀ * t) ∧
      ‖D0‖ ≤ K₀ ^ 2 * S ∧
      ‖Pz - P0‖ ≤ K₀ ^ 2 * t * Real.exp (K₀ * t) ∧
      ‖Pz - P0 - z • D0‖ ≤ K₀ ^ 3 * t ^ 2 * Real.exp (K₀ * t))
    (hexp : ∀ (w : Word K) (z : ℝ),
      let S := duration w
      let t := |z| * S
      let Yε := V.induced hInv (Yword_mem_transferAlgebra w z)
      let U0 := V.induced hInv (Yword_mem_transferAlgebra w 0)
      let W0 := V.induced hInv (variation_mem_transferAlgebra w)
      ‖Yε‖ ≤ K₀ * Real.exp (K₀ * t) ∧
      ‖W0‖ ≤ K₀ ^ 2 * S ∧
      ‖Yε - U0‖ ≤ K₀ ^ 2 * t * Real.exp (K₀ * t) ∧
      ‖Yε - U0 - z • W0‖ ≤ K₀ ^ 3 * t ^ 2 * Real.exp (K₀ * t))
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    {ℋ : Set (V.Op × ℝ)}
    (hH2 : ∀ δ > 0, ∀ᶠ k in atTop, ∀ w : Word K, ε k * duration w ≤ 1 →
      ∃ p ∈ ℋ, dist (V.induced hInv (Yword_mem_transferAlgebra w (ε k)), ε k * duration w) p < δ)
    {b : ℝ} {N : V.Space → ℝ} (hN : IsNormOn V N)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hequiv : ∀ x, C₁ * ‖x‖ ≤ N x ∧ N x ≤ C₂ * ‖x‖)
    (hN_H : ∀ p ∈ ℋ, ∀ x, N (p.1 x) ≤ Real.exp (b * p.2) * N x) :
    ∀ pair ∈ driftPairs K V, ∀ (x : V.Space) (p : V.Space →ₗ[ℝ] ℝ),
      N x = 1 → UnitDual V N p → p (pair.1 x) = 1 → p (pair.2 x) ≤ b := by
  let _ := Factor.factorNormedSpace V
  let _ : NormedRing V.Op := ContinuousLinearMap.toNormedRing
  let _ : NormedSpace ℝ V.Op := ContinuousLinearMap.toNormedSpace
  have hN_nn : ∀ x, 0 ≤ N x := fun x => (mul_nonneg hC₁.le (norm_nonneg x)).trans (hequiv x).1
  rintro ⟨Uop, Dop⟩ ⟨w, u, v, huv, hdur, hlim⟩ x p hx hp hpUx
  -- Prove `N (Uop x + h • Dop x) ≤ (exp (b * h) + C_N * h^2) * N x` for every `h ∈ (0, 1)`
  let C_N : ℝ := (C₂ / C₁) * K₀ ^ 3 * Real.exp K₀
  have hslide : ∀ h : ℝ, 0 < h → h < 1 →
      N (Uop x + h • Dop x) ≤ (Real.exp (b * h) + C_N * h ^ 2) * N x := by
    intro h hh0 hh1
    refine le_of_forall_pos_le_add fun η₀ hη₀ => ?_
    let η : ℝ := min η₀ 1
    have hη : 0 < η := lt_min hη₀ zero_lt_one
    have hη_le1 : η ≤ 1 := min_le_right _ _
    have hη_le0 : η ≤ η₀ := min_le_left _ _
    -- Finite η₁-net of compact `quotientFast K V` consisting of actual fast words
    let CV := K₀ * Real.exp K₀
    have hU_mem : ∀ w' : Word K, V.induced hInv (Yword_mem_transferAlgebra w' 0) ∈ quotientFast K V :=
      fun w' => subset_closure ⟨w', Factor.induces_induced hInv _⟩
    let η₁ : ℝ := min (1 / 2) (η / (32 * (C₂ / C₁ + 1) * (K₀ * Real.exp K₀ + 1) ^ 4))
    have hη₁ : 0 < η₁ := by positivity
    obtain ⟨δ_cut, hδ_cut, hcut⟩ := approx_cut_dwell hM (η := η₁) hη₁
    obtain ⟨net, hnet_cov⟩ := (isCompact_quotientFast hB).elim_finite_subcover
      (fun T : {T : V.Op // ∃ w' : Word K, T = V.induced hInv (Yword_mem_transferAlgebra w' 0)} =>
        Metric.ball T.val η₁)
      (fun _ => Metric.isOpen_ball)
      (fun T hT => by
        obtain ⟨_, ⟨w', hw'⟩, hd⟩ := Metric.mem_closure_iff.mp hT η₁ hη₁
        have heq := Factor.induces_unique hw' (Factor.induces_induced hInv (Yword_mem_transferAlgebra w' 0))
        exact Set.mem_iUnion.mpr ⟨⟨V.induced hInv (Yword_mem_transferAlgebra w' 0), ⟨w', rfl⟩⟩,
          by simpa [heq, dist_comm] using hd⟩)
    -- Choose a concrete word for each element in `net`
    choose netW hnetW using fun t : net => t.val.property
    let Tnet_max : ℝ := ∑ t : net, duration (netW t)
    -- Uniformly bound `dist` between `A_k` and `Uop + h • Dop` and exterior approx error
    have hlim_U : Tendsto (fun m => u m) atTop (𝓝 Uop) := (continuous_fst.tendsto _).comp hlim
    have hlim_D : Tendsto (fun m => (duration (w m))⁻¹ • v m) atTop (𝓝 Dop) :=
      (continuous_snd.tendsto _).comp hlim
    -- Note `u m = V.induced hInv (Yword_mem_transferAlgebra (w m) 0)` and similarly for `v m`
    have hu_eq : ∀ m, u m = V.induced hInv (Yword_mem_transferAlgebra (w m) 0) :=
      fun m => Factor.induces_unique (huv m).2.1 (Factor.induces_induced hInv _)
    have hv_eq : ∀ m, v m = V.induced hInv (variation_mem_transferAlgebra (w m)) :=
      fun m => Factor.induces_unique (huv m).2.2 (Factor.induces_induced hInv _)
    -- Choose `δ_H > 0` for (H2) so any `q ∈ E (φ k)` has `p' ∈ ℋ` with `dist q p' < δ_H`
    let δ_H : ℝ := min ((1 - h) / 2)
      (min (η / (16 * C₂ * C₁⁻¹ + 1)) (η / (16 * (|b| + 1) * Real.exp (|b| + 1) + 1)))
    have hδ_H : 0 < δ_H := by positivity
    -- Pick a single sufficiently large `k` where all asymptotic errors are tiny!
    have hlarge_k : ∃ k : ℕ,
        ε k * (2 * Tnet_max + 4 * (Real.sqrt (ε k))⁻¹) < min ((1 - h) / 2) δ_H ∧
        ε k < δ_cut ∧
        (∀ t : net, K₀ ^ 2 * (ε k * duration (netW t)) *
            Real.exp (K₀ * (ε k * duration (netW t))) < η₁) ∧
        (∀ w' : Word K, ε k * duration w' ≤ 1 → ∃ p' ∈ ℋ, dist (V.induced hInv (Yword_mem_transferAlgebra w' (ε k)), ε k * duration w') p' < δ_H) ∧
        (∃ m : ℕ,
          h / ε k * (K₀ ^ 2 * 16 / η * (C₂ / C₁ + 1) + 1) ≤ duration (w m) ∧
          dist (u m) Uop < η / (8 * C₂ * C₁⁻¹ + 1) ∧
          dist ((duration (w m))⁻¹ • v m) Dop < η / (8 * (h + 1) * C₂ * C₁⁻¹ + 1)) := by
      have h1_lim : Tendsto (fun k => ε k * (2 * Tnet_max + 4 * (Real.sqrt (ε k))⁻¹)) atTop (𝓝 0) := by
        have ha : Tendsto (fun k => ε k * (2 * Tnet_max)) atTop (𝓝 0) := by
          simpa using hε_lim.mul_const _
        have hb' : Tendsto (fun k => 4 * Real.sqrt (ε k)) atTop (𝓝 0) := by
          simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hε_lim).const_mul 4
        have hcongr : (fun k => ε k * (2 * Tnet_max + 4 * (Real.sqrt (ε k))⁻¹)) =
            fun k => ε k * (2 * Tnet_max) + 4 * Real.sqrt (ε k) := by
          funext k
          rw [mul_add, mul_left_comm (ε k) 4]
          congr 1; congr 1
          rw [show ε k * (Real.sqrt (ε k))⁻¹ =
              Real.sqrt (ε k) * Real.sqrt (ε k) * (Real.sqrt (ε k))⁻¹ by
                rw [Real.mul_self_sqrt (hε_pos k).le],
            mul_inv_cancel_right₀ (Real.sqrt_pos.mpr (hε_pos k)).ne']
        rw [hcongr]; simpa using ha.add hb'
      have h3_ev : ∀ᶠ k in atTop, ∀ t : net, K₀ ^ 2 * (ε k * duration (netW t)) *
          Real.exp (K₀ * (ε k * duration (netW t))) < η₁ := by
        have hsingle : ∀ t : net, ∀ᶠ k in atTop, K₀ ^ 2 * (ε k * duration (netW t)) *
            Real.exp (K₀ * (ε k * duration (netW t))) < η₁ := fun t => by
          have ht : Tendsto (fun k => ε k * duration (netW t)) atTop (𝓝 0) := by
            simpa using hε_lim.mul_const (duration (netW t))
          have hlimt : Tendsto (fun k => K₀ ^ 2 * (ε k * duration (netW t)) *
              Real.exp (K₀ * (ε k * duration (netW t)))) atTop (𝓝 0) := by
            have ha' : Tendsto (fun k => K₀ ^ 2 * (ε k * duration (netW t))) atTop (𝓝 0) := by
              simpa using ht.const_mul (K₀ ^ 2)
            have hb'' : Tendsto (fun k => K₀ * (ε k * duration (netW t))) atTop (𝓝 0) := by
              simpa using ht.const_mul K₀
            have hc' : Tendsto (fun k => Real.exp (K₀ * (ε k * duration (netW t)))) atTop (𝓝 1) := by
              simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hb''
            simpa using ha'.mul hc'
          exact hlimt.eventually (gt_mem_nhds hη₁)
        exact Filter.eventually_all.mpr hsingle
      have hpos_m : (0 : ℝ) < min ((1 - h) / 2) δ_H := lt_min (by linarith) hδ_H
      have hpos_U : (0 : ℝ) < η / (8 * C₂ * C₁⁻¹ + 1) := by positivity
      have hpos_D : (0 : ℝ) < η / (8 * (h + 1) * C₂ * C₁⁻¹ + 1) := by positivity
      obtain ⟨k, ⟨⟨hk1, hk2⟩, hk3⟩, hk4⟩ :=
        (((h1_lim.eventually (gt_mem_nhds hpos_m)).and
          (hε_lim.eventually (gt_mem_nhds hδ_cut))).and h3_ev).and (hH2 δ_H hδ_H) |>.exists
      obtain ⟨m, hm1, hm2, hm3⟩ :=
        ((hdur.eventually (eventually_ge_atTop (h / ε k * (K₀ ^ 2 * 16 / η * (C₂ / C₁ + 1) + 1)))).and
          ((Metric.tendsto_nhds.mp hlim_U _ hpos_U).and
            (Metric.tendsto_nhds.mp hlim_D _ hpos_D))).exists
      exact ⟨k, hk1, hk2, hk3, hk4, m, hm1, hm2, hm3⟩
    obtain ⟨k, hk_t, hk_cut, hk_net, hk_H2, m, hm_S, hm_U, hm_D⟩ := hlarge_k
    let Δ := h / ε k
    have hΔ_pos : 0 < Δ := div_pos hh0 (hε_pos k)
    let S := duration (w m)
    have hS_pos : 0 < S := (huv m).1
    let M : ℕ := Nat.floor (S / Δ)
    have hM_ge : 1 ≤ M := by
      have h1 : (1 : ℝ) ≤ S / Δ := by
        rw [one_le_div hΔ_pos]
        refine le_trans ?_ hm_S
        have : 0 ≤ K₀ ^ 2 * 16 / η * (C₂ / C₁ + 1) := by positivity
        nlinarith
      exact Nat.le_floor (by simpa using h1)
    have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMΔ_le : (M : ℝ) * Δ ≤ S := by
      have := Nat.floor_le (div_nonneg hS_pos.le hΔ_pos.le)
      rwa [le_div_iff₀ hΔ_pos] at this
    have hMΔ_ge : S - Δ < (M : ℝ) * Δ := by
      have := Nat.lt_floor_add_one (S / Δ)
      have hm' := mul_lt_mul_of_pos_right this hΔ_pos
      rw [div_mul_cancel₀ _ hΔ_pos.ne', add_mul, one_mul] at hm'
      linarith
    -- Discrete blocks X j for j ∈ range M
    let X : ℕ → V.Op := fun j =>
      V.induced hInv (activeProduct_mem_transferAlgebra (restrictWord (w m) (j * Δ) ((j + 1) * Δ)) (ε k))
    let Dblk : ℕ → V.Op := fun j =>
      V.induced hInv (activeDeriv_mem_transferAlgebra (restrictWord (w m) (j * Δ) ((j + 1) * Δ)))
    let A : V.Op := (M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, X j
    -- Step 1: exact average bound `‖A - (u m + h • (S⁻¹ • v m))‖ ≤ K₀^3 * exp K₀ * h^2 + o(1)`
    have hsum_D : ∑ j ∈ Finset.range M, Dblk j =
        V.induced hInv (activeDeriv_mem_transferAlgebra (restrictWord (w m) 0 ((M : ℝ) * Δ))) := by
      have hrec : ∀ n : ℕ, ∑ j ∈ Finset.range n, Dblk j =
          V.induced hInv (activeDeriv_mem_transferAlgebra (restrictWord (w m) 0 ((n : ℝ) * Δ))) := by
        intro n
        induction n with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
          refine (Factor.induces_unique (Factor.induces_induced hInv _) ?_).symm
          have h0 : activeDeriv (restrictWord (w m) 0 0) = 0 := by
            have : ∀ (u : Word K) (a : ℝ), activeDeriv (restrictWord u a a) = 0 := fun u a => by
              induction u generalizing a with
              | nil => simp [restrictWord, activeDeriv]
              | cons dw rest ih =>
                simp [restrictWord, activeDeriv, dwellDeriv, ih]
            exact this (w m) 0
          rw [h0]; exact Factor.induces_zero
        | succ n ihn =>
          rw [Finset.sum_range_succ, ihn]
          refine Factor.induces_unique
            (Factor.induces_add (Factor.induces_induced hInv _) (Factor.induces_induced hInv _)) ?_
          have hcast : ((n + 1 : ℕ) : ℝ) * Δ = ((n : ℝ) + 1) * Δ := by push_cast; rfl
          rw [hcast, activeDeriv_restrictWord_add (w m) (by positivity) (by linarith)]
          exact Factor.induces_induced hInv _
      exact hrec M
    have havg_D : ‖ε k • ((M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, Dblk j) - h • (S⁻¹ • v m)‖ ≤
        4 * K₀ ^ 2 * h * (Δ / S) := by
      have hrem_D : ‖v m - ∑ j ∈ Finset.range M, Dblk j‖ ≤ K₀ ^ 2 * Δ := by
        rw [hv_eq m, hsum_D]
        have hsub : V.induced hInv (variation_mem_transferAlgebra (w m)) -
            V.induced hInv (activeDeriv_mem_transferAlgebra (restrictWord (w m) 0 ((M : ℝ) * Δ))) =
            V.induced hInv (activeDeriv_mem_transferAlgebra (restrictWord (w m) ((M : ℝ) * Δ) S)) := by
          refine Factor.induces_unique (Factor.induces_sub
            (Factor.induces_induced hInv _) (Factor.induces_induced hInv _)) ?_
          have hadd := activeDeriv_restrictWord_add (w m) (a := 0) (c := (M : ℝ) * Δ) (b := S)
            (by positivity) hMΔ_le
          rw [activeDeriv_restrictWord_full (w m)] at hadd
          rw [← hadd, add_sub_cancel_left]
          exact Factor.induces_induced hInv _
        rw [hsub]
        have hbd := (hexp_act (restrictWord (w m) ((M : ℝ) * Δ) S)
          (restrictWord_valid (w m) hMΔ_le) 0).2.1
        rw [activeTotal_restrictWord (w m) hMΔ_le,
          min_eq_left le_rfl, max_eq_right hS_pos.le,
          min_eq_right hMΔ_le, max_eq_right (by positivity)] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have hD_norm : ‖v m‖ ≤ K₀ ^ 2 * S := by rw [hv_eq m]; exact (hexp (w m) 0).2.1
      have hsplit : ε k • ((M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, Dblk j) - h • (S⁻¹ • v m) =
          (h / ((M : ℝ) * Δ)) • (∑ j ∈ Finset.range M, Dblk j - v m) +
          (h / ((M : ℝ) * Δ) - h / S) • v m := by
        have h1 : ε k * (M : ℝ)⁻¹ = h / ((M : ℝ) * Δ) := by
          simp only [Δ]; field_simp [(hε_pos k).ne', hM_pos.ne']
        have h2 : h * S⁻¹ = h / S := by ring
        rw [smul_smul, smul_smul, h1, h2, smul_sub, sub_smul]
        abel
      rw [hsplit]
      have hMΔ_pos : 0 < (M : ℝ) * Δ := mul_pos hM_pos hΔ_pos
      have hMΔ_ge_half : S / 2 ≤ (M : ℝ) * Δ := by
        have h1 : Δ ≤ S / 2 := by
          have : (2 : ℝ) * Δ ≤ S := by
            refine le_trans ?_ hm_S
            have hbig : 1 ≤ K₀ ^ 2 * 16 / η * (C₂ / C₁ + 1) := by
              have h1' : 1 ≤ K₀ ^ 2 := by nlinarith [hK₀]
              have h2' : 1 ≤ 16 / η := (one_le_div hη).mpr (by linarith)
              have h3' : 1 ≤ C₂ / C₁ + 1 := by linarith [show 0 ≤ C₂ / C₁ by positivity]
              have h4' : 1 ≤ K₀ ^ 2 * (16 / η) := one_le_mul_of_one_le_of_one_le h1' h2'
              have h5' : K₀ ^ 2 * (16 / η) = K₀ ^ 2 * 16 / η := by ring
              rw [h5'] at h4'
              exact one_le_mul_of_one_le_of_one_le h4' h3'
            change Δ * (K₀ ^ 2 * 16 / η * (C₂ / C₁ + 1) + 1) ≤ S at hm_S
            nlinarith [hΔ_pos]
          linarith
        linarith
      have ht1 : ‖(h / ((M : ℝ) * Δ)) • (∑ j ∈ Finset.range M, Dblk j - v m)‖ ≤
          K₀ ^ 2 * h * (Δ / ((M : ℝ) * Δ)) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
        calc h / ((M : ℝ) * Δ) * ‖v m - ∑ j ∈ Finset.range M, Dblk j‖
            ≤ h / ((M : ℝ) * Δ) * (K₀ ^ 2 * Δ) := by gcongr
          _ = K₀ ^ 2 * h * (Δ / ((M : ℝ) * Δ)) := by ring
      have ht2 : ‖(h / ((M : ℝ) * Δ) - h / S) • v m‖ ≤
          K₀ ^ 2 * h * (Δ / ((M : ℝ) * Δ)) := by
        have hdiff_nn : 0 ≤ h / ((M : ℝ) * Δ) - h / S :=
          sub_nonneg.mpr (div_le_div_of_nonneg_left hh0.le hMΔ_pos hMΔ_le)
        rw [norm_smul, Real.norm_of_nonneg hdiff_nn]
        have hdiff_eq : h / ((M : ℝ) * Δ) - h / S = h * (S - (M : ℝ) * Δ) / ((M : ℝ) * Δ * S) := by
          field_simp [hMΔ_pos.ne', hS_pos.ne']
        rw [hdiff_eq]
        calc h * (S - (M : ℝ) * Δ) / ((M : ℝ) * Δ * S) * ‖v m‖
            ≤ h * Δ / ((M : ℝ) * Δ * S) * (K₀ ^ 2 * S) := by gcongr; linarith
          _ = K₀ ^ 2 * h * (Δ / ((M : ℝ) * Δ)) := by field_simp [hS_pos.ne', hMΔ_pos.ne']
      have hfinal : Δ / ((M : ℝ) * Δ) ≤ Δ / S * 2 := by
        rw [div_le_iff₀ hMΔ_pos]
        calc Δ = Δ / S * S := by field_simp [hS_pos.ne']
          _ ≤ Δ / S * (2 * ((M : ℝ) * Δ)) := by gcongr; linarith
          _ = Δ / S * 2 * ((M : ℝ) * Δ) := by ring
      exact (norm_add_le _ _).trans (by
        have : 0 ≤ K₀ ^ 2 * h := by positivity
        nlinarith)
    -- Average second-order error bound: `‖A - (u m + h • (S⁻¹ • v m))‖ ≤ K₀^3 * exp K₀ * h^2 + 4 K₀^2 h (Δ / S)`
    have hA_diff : ‖A - (u m + h • (S⁻¹ • v m))‖ ≤
        K₀ ^ 3 * Real.exp K₀ * h ^ 2 + 4 * K₀ ^ 2 * h * (Δ / S) := by
      have hsum_u : A - (u m + ε k • ((M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, Dblk j)) =
          (M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, (X j - u m - ε k • Dblk j) := by
        simp only [A, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          ← Finset.smul_sum, smul_sub, smul_smul, smul_comm (ε k) (M : ℝ)⁻¹,
          Nat.cast_smul_eq_nsmul ℝ]
        rw [show (M : ℝ)⁻¹ • (M • u m) = u m by
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hM_pos.ne', one_smul]]
        abel
      have hrem_avg : ‖A - (u m + ε k • ((M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, Dblk j))‖ ≤
          K₀ ^ 3 * Real.exp K₀ * h ^ 2 := by
        rw [hsum_u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
        have hsum_le : ‖∑ j ∈ Finset.range M, (X j - u m - ε k • Dblk j)‖ ≤
            ∑ _j ∈ Finset.range M, K₀ ^ 3 * Real.exp K₀ * h ^ 2 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          have hjb : ((j : ℝ) + 1) * Δ ≤ S := by
            have hlt : j + 1 ≤ M := Finset.mem_range.mp hj
            have hle : ((j : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hlt
            exact (mul_le_mul_of_nonneg_right hle hΔ_pos.le).trans hMΔ_le
          have hbd := (hexp_act (restrictWord (w m) (j * Δ) ((j + 1) * Δ))
            (restrictWord_valid (w m) (by linarith)) (ε k)).2.2.2
          have hact : activeTotal (restrictWord (w m) (j * Δ) ((j + 1) * Δ)) = Δ := by
            rw [activeTotal_restrictWord (w m) (by linarith),
              min_eq_right hjb, max_eq_right (by positivity),
              min_eq_right (by linarith), max_eq_right (by positivity)]
            ring
          have h0_eq : V.induced hInv (activeProduct_mem_transferAlgebra
              (restrictWord (w m) (j * Δ) ((j + 1) * Δ)) 0) = u m := by
            rw [hu_eq m]
            refine Factor.induces_unique (Factor.induces_induced hInv _) ?_
            have hto : ∀ (u : Word K) (a b : ℝ), ActiveDwell.toWord (restrictWord u a b) = u :=
              fun u a b => by
                induction u generalizing a b with
                | nil => simp [restrictWord, ActiveDwell.toWord]
                | cons e tl ih =>
                  simp only [restrictWord, ActiveDwell.toWord, List.map_cons]
                  exact congrArg (e :: ·) (ih _ _)
            rw [activeProduct_zero_eq, hto]; exact Factor.induces_induced hInv _
          rw [hact, abs_of_pos (hε_pos k), show ε k * Δ = h from mul_div_cancel₀ _ (hε_pos k).ne',
            h0_eq] at hbd
          exact hbd.trans (by
            calc K₀ ^ 3 * h ^ 2 * Real.exp (K₀ * h)
                ≤ K₀ ^ 3 * h ^ 2 * Real.exp (K₀ * 1) := by gcongr
              _ = K₀ ^ 3 * Real.exp K₀ * h ^ 2 := by rw [mul_one]; ring)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
        calc (M : ℝ)⁻¹ * ‖∑ j ∈ Finset.range M, (X j - u m - ε k • Dblk j)‖
            ≤ (M : ℝ)⁻¹ * ((M : ℝ) * (K₀ ^ 3 * Real.exp K₀ * h ^ 2)) := by gcongr
          _ = K₀ ^ 3 * Real.exp K₀ * h ^ 2 := inv_mul_cancel_left₀ hM_pos.ne' _
      have htri := norm_add_le
        (A - (u m + ε k • ((M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, Dblk j)))
        (ε k • ((M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, Dblk j) - h • (S⁻¹ • v m))
      rw [show A - (u m + ε k • ((M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, Dblk j)) +
            (ε k • ((M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, Dblk j) - h • (S⁻¹ • v m)) =
          A - (u m + h • (S⁻¹ • v m)) by abel] at htri
      linarith
    -- Step 2: every block `X j` is approximated in `E (φ k)` with error `≤ 8 * η₁ * (CV + 1)^4`!
    have hX_bd : ∀ j ∈ Finset.range M,
        N (X j x) ≤ (Real.exp (b * h + 2 * |b| * δ_H) +
          (C₂ / C₁) * (δ_H + 8 * η₁ * (CV + 1) ^ 4)) * N x := by
      intro j hj
      have hjb : ((j : ℝ) + 1) * Δ ≤ S := by
        have hlt : j + 1 ≤ M := Finset.mem_range.mp hj
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hΔ_pos.le).trans hMΔ_le
      have hnet_approx : ∀ (u₀ : Word K), ∃ (t : net),
          ‖V.induced hInv (Yword_mem_transferAlgebra (netW t) (ε k)) -
            V.induced hInv (Yword_mem_transferAlgebra u₀ 0)‖ ≤ 2 * η₁ ∧
          duration (netW t) ≤ Tnet_max := fun u₀ => by
        have hcov := hnet_cov (hU_mem u₀)
        simp only [Set.mem_iUnion] at hcov
        obtain ⟨t, ht_net, ht_ball⟩ := hcov
        refine ⟨⟨t, ht_net⟩, ?_, Finset.single_le_sum (fun s _ => duration_nonneg (netW s)) (Finset.mem_univ _)⟩
        have h1 : dist (V.induced hInv (Yword_mem_transferAlgebra u₀ 0)) t.val < η₁ := by
          simpa [Metric.mem_ball] using ht_ball
        have h2 : ‖V.induced hInv (Yword_mem_transferAlgebra (netW ⟨t, ht_net⟩) (ε k)) -
            V.induced hInv (Yword_mem_transferAlgebra (netW ⟨t, ht_net⟩) 0)‖ < η₁ := by
          have hb' := (hexp (netW ⟨t, ht_net⟩) (ε k)).2.2.1
          simp only [abs_of_pos (hε_pos k)] at hb'
          exact hb'.trans_lt (hk_net ⟨t, ht_net⟩)
        have ht_eq : t.val = V.induced hInv (Yword_mem_transferAlgebra (netW ⟨t, ht_net⟩) 0) :=
          hnetW ⟨t, ht_net⟩
        have htri := norm_add_le
          (V.induced hInv (Yword_mem_transferAlgebra (netW ⟨t, ht_net⟩) (ε k)) -
            V.induced hInv (Yword_mem_transferAlgebra (netW ⟨t, ht_net⟩) 0))
          (V.induced hInv (Yword_mem_transferAlgebra (netW ⟨t, ht_net⟩) 0) -
            V.induced hInv (Yword_mem_transferAlgebra u₀ 0))
        rw [sub_add_sub_cancel] at htri
        rw [ht_eq, dist_comm, dist_eq_norm] at h1
        linarith
      have hex_word : ∃ w_app : Word K, ε k * duration w_app ≤ 1 ∧
          h ≤ ε k * duration w_app ∧
          ε k * duration w_app ≤ h + δ_H ∧
          ‖X j - V.induced hInv (Yword_mem_transferAlgebra w_app (ε k))‖ ≤
            8 * η₁ * (CV + 1) ^ 4 :=
        approx_window_word hInv hK₀ hexp_act netW (hε_pos k) hh0 hh1 rfl hη₁ (min_le_left _ _)
          (hk_t.trans_le (min_le_left _ _)) (hk_t.trans_le (min_le_right _ _))
          (hcut (ε k) (hε_pos k) hk_cut) hnet_approx (w m) j hjb
      obtain ⟨w_app, hw1, hwt_ge, hwt_le, hwe⟩ := hex_word
      obtain ⟨p', hp'ℋ, hp'd⟩ := hk_H2 w_app hw1
      have hdist1 : ‖V.induced hInv (Yword_mem_transferAlgebra w_app (ε k)) - p'.1‖ < δ_H := by
        have : dist (V.induced hInv (Yword_mem_transferAlgebra w_app (ε k))) p'.1 < δ_H :=
          (le_max_left _ _).trans_lt hp'd
        rwa [dist_eq_norm] at this
      have hdist2 : |ε k * duration w_app - p'.2| < δ_H := by
        have : dist (ε k * duration w_app) p'.2 < δ_H := (le_max_right _ _).trans_lt hp'd
        rwa [Real.dist_eq] at this
      have hp't : p'.2 ≤ h + 2 * δ_H := by linarith [(abs_le.mp hdist2.le).1]
      have hdiff_op : ‖X j - p'.1‖ ≤ δ_H + 8 * η₁ * (CV + 1) ^ 4 := by
        have htri := norm_add_le (X j - V.induced hInv (Yword_mem_transferAlgebra w_app (ε k)))
          (V.induced hInv (Yword_mem_transferAlgebra w_app (ε k)) - p'.1)
        rw [sub_add_sub_cancel] at htri
        linarith
      have hN_p' : N (p'.1 x) ≤ Real.exp (b * h + 2 * |b| * δ_H) * N x := by
        refine (hN_H p' hp'ℋ x).trans ?_
        have hp't_lo : h - 2 * δ_H ≤ p'.2 := by linarith [(abs_le.mp hdist2.le).2]
        have hbe : b * p'.2 ≤ b * h + 2 * |b| * δ_H := by
          have hdiff_abs : |p'.2 - h| ≤ 2 * δ_H := abs_le.mpr ⟨by linarith, by linarith⟩
          calc b * p'.2 = b * h + b * (p'.2 - h) := by ring
            _ ≤ b * h + |b * (p'.2 - h)| := by linarith [le_abs_self (b * (p'.2 - h))]
            _ = b * h + |b| * |p'.2 - h| := by rw [abs_mul]
            _ ≤ b * h + |b| * (2 * δ_H) := by gcongr
            _ = b * h + 2 * |b| * δ_H := by ring
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbe) (hN_nn x)
      have hC1 : ‖x‖ ≤ C₁⁻¹ * N x := by
        have := (hequiv x).1; rwa [le_inv_mul_iff₀ hC₁]
      have hN_err : N ((X j - p'.1) x) ≤ (C₂ / C₁) * (δ_H + 8 * η₁ * (CV + 1) ^ 4) * N x := by
        calc _ ≤ C₂ * ‖(X j - p'.1) x‖ := (hequiv _).2
          _ ≤ C₂ * (‖X j - p'.1‖ * ‖x‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ C₂ * ((δ_H + 8 * η₁ * (CV + 1) ^ 4) * (C₁⁻¹ * N x)) := by gcongr
          _ = _ := by ring
      have htri := hN.2.2.1 (p'.1 x) ((X j - p'.1) x)
      have hadd : p'.1 x + (X j - p'.1) x = X j x := by
        simp [ContinuousLinearMap.sub_apply]
      rw [hadd] at htri
      linarith only [htri, hN_p', hN_err]
    -- Assemble `N (A x)` and compare with `N (Uop x + h • Dop x)`
    have hA_bd : N (A x) ≤ (Real.exp (b * h) + (Real.exp (2 * |b| * δ_H) - 1) * Real.exp (b * h) +
        (C₂ / C₁) * (δ_H + 8 * η₁ * (CV + 1) ^ 4)) * N x := by
      -- Average bound by subadditivity of N
      have hsum_N : ∀ (s : Finset ℕ) (f : ℕ → V.Space), N (∑ j ∈ s, f j) ≤ ∑ j ∈ s, N (f j) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [hN.1]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (hN.2.2.1 _ _).trans (add_le_add le_rfl ih)
      have : N (A x) ≤ (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, N (X j x) := by
        simp only [A, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
          hN.2.2.2, abs_of_pos (inv_pos.mpr hM_pos)]
        exact mul_le_mul_of_nonneg_left (hsum_N _ _) (inv_nonneg.mpr hM_pos.le)
      refine this.trans ?_
      have hle := Finset.sum_le_sum hX_bd
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
      calc (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, N (X j x)
          ≤ (M : ℝ)⁻¹ * ((M : ℝ) * ((Real.exp (b * h + 2 * |b| * δ_H) +
              (C₂ / C₁) * (δ_H + 8 * η₁ * (CV + 1) ^ 4)) * N x)) := by gcongr
        _ = (Real.exp (b * h + 2 * |b| * δ_H) +
              (C₂ / C₁) * (δ_H + 8 * η₁ * (CV + 1) ^ 4)) * N x := inv_mul_cancel_left₀ hM_pos.ne' _
        _ = (Real.exp (b * h) + (Real.exp (2 * |b| * δ_H) - 1) * Real.exp (b * h) +
              (C₂ / C₁) * (δ_H + 8 * η₁ * (CV + 1) ^ 4)) * N x := by
            rw [Real.exp_add]; ring
    -- Compare `N (Uop x + h • Dop x)` with `N (A x)`
    have hC1 : ‖x‖ ≤ C₁⁻¹ * N x := by
      have := (hequiv x).1; rwa [le_inv_mul_iff₀ hC₁]
    have hUA_norm : ‖(Uop + h • Dop) - A‖ ≤
        K₀ ^ 3 * Real.exp K₀ * h ^ 2 +
          η / (8 * C₂ * C₁⁻¹ + 1) +
          h * (η / (8 * (h + 1) * C₂ * C₁⁻¹ + 1)) +
          4 * K₀ ^ 2 * h * (Δ / S) := by
      have h1 : ‖Uop - u m‖ < η / (8 * C₂ * C₁⁻¹ + 1) := by
        rw [← dist_eq_norm, dist_comm]; exact hm_U
      have h2 : ‖h • (Dop - S⁻¹ • v m)‖ < h * (η / (8 * (h + 1) * C₂ * C₁⁻¹ + 1)) := by
        rw [norm_smul, Real.norm_of_nonneg hh0.le]
        refine mul_lt_mul_of_pos_left ?_ hh0
        rw [← dist_eq_norm, dist_comm]; exact hm_D
      have hsplit : (Uop + h • Dop) - A =
          (Uop - u m) + h • (Dop - S⁻¹ • v m) + ((u m + h • (S⁻¹ • v m)) - A) := by
        simp [smul_sub]; abel
      rw [hsplit]
      have hs := (norm_add_le ((Uop - u m) + h • (Dop - S⁻¹ • v m))
        ((u m + h • (S⁻¹ • v m)) - A)).trans (add_le_add (norm_add_le _ _) le_rfl)
      rw [norm_sub_rev (u m + h • (S⁻¹ • v m)) A] at hs
      linarith only [hs, h1.le, h2.le, hA_diff]
    have hUA_N : N ((Uop + h • Dop) x - A x) ≤
        (C_N * h ^ 2 +
          C₂ * C₁⁻¹ * (η / (8 * C₂ * C₁⁻¹ + 1) +
            h * (η / (8 * (h + 1) * C₂ * C₁⁻¹ + 1)) +
            4 * K₀ ^ 2 * h * (Δ / S))) * N x := by
      have h1 : ‖((Uop + h • Dop) - A) x‖ ≤ ‖(Uop + h • Dop) - A‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm ((Uop + h • Dop) - A) x
      have h2 : ‖(Uop + h • Dop) - A‖ * ‖x‖ ≤ ‖(Uop + h • Dop) - A‖ * (C₁⁻¹ * N x) :=
        mul_le_mul_of_nonneg_left hC1 (norm_nonneg ((Uop + h • Dop) - A))
      have h3 : N ((Uop + h • Dop) x - A x) ≤ C₂ * (‖(Uop + h • Dop) - A‖ * (C₁⁻¹ * N x)) :=
        (hequiv _).2.trans (mul_le_mul_of_nonneg_left (h1.trans h2) hC₂.le)
      have h4 : C₂ * (‖(Uop + h • Dop) - A‖ * (C₁⁻¹ * N x)) =
          (C₂ * C₁⁻¹ * ‖(Uop + h • Dop) - A‖) * N x := by ring
      rw [h4] at h3
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ (hN_nn x))
      have h5 := mul_le_mul_of_nonneg_left hUA_norm (show 0 ≤ C₂ * C₁⁻¹ by positivity)
      have hc : C₂ * C₁⁻¹ * (K₀ ^ 3 * Real.exp K₀ * h ^ 2) = C_N * h ^ 2 := by
        simp only [C_N]; ring
      linarith only [h5, hc]
    have htri : N (Uop x + h • Dop x) ≤ N (A x) + N ((Uop + h • Dop) x - A x) := by
      have h1 := hN.2.2.1 (A x) ((Uop + h • Dop) x - A x)
      have h2 : A x + ((Uop + h • Dop) x - A x) = (Uop + h • Dop) x := add_sub_cancel _ _
      rw [h2] at h1
      exact h1
    -- Each of the 4 error terms is `≤ η / 4`! (Wait: use `δ_H` small for `exp(2|b|δ_H)-1`!)
    have he1 : C₂ * C₁⁻¹ * (η / (8 * C₂ * C₁⁻¹ + 1)) ≤ η / 8 := by
      have h0 : 0 ≤ C₂ * C₁⁻¹ := by positivity
      have hpos1 : 0 < 8 * C₂ * C₁⁻¹ + 1 := by linarith only [h0]
      rw [mul_div_assoc', div_le_div_iff₀ hpos1 (by norm_num : (0 : ℝ) < 8)]
      nlinarith only [hη.le, h0]
    have he2 : C₂ * C₁⁻¹ * (h * (η / (8 * (h + 1) * C₂ * C₁⁻¹ + 1))) ≤ η / 8 := by
      have h0 : 0 ≤ C₂ * C₁⁻¹ := by positivity
      have hpos2 : 0 < 8 * (h + 1) * C₂ * C₁⁻¹ + 1 := by nlinarith only [h0, hh0.le]
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hpos2 (by norm_num : (0 : ℝ) < 8)]
      have h1' : C₂ * C₁⁻¹ * h ≤ (h + 1) * C₂ * C₁⁻¹ := by nlinarith only [h0, hh0.le]
      nlinarith only [hη.le, h1', h0]
    have he3 : C₂ * C₁⁻¹ * (4 * K₀ ^ 2 * h * (Δ / S)) ≤ η / 4 := by
      have hΔS : Δ / S ≤ η / (16 * K₀ ^ 2 * (C₂ / C₁ + 1)) := by
        have hm' : Δ * (K₀ ^ 2 * 16 / η * (C₂ / C₁ + 1)) ≤ S := by
          have hΔ0 : 0 ≤ Δ := hΔ_pos.le
          change Δ * (K₀ ^ 2 * 16 / η * (C₂ / C₁ + 1) + 1) ≤ S at hm_S
          nlinarith only [hΔ0, hm_S]
        rw [div_le_div_iff₀ hS_pos (by positivity)]
        have hm2 := mul_le_mul_of_nonneg_left hm' hη.le
        rw [show η * (Δ * (K₀ ^ 2 * 16 / η * (C₂ / C₁ + 1))) =
            Δ * (16 * K₀ ^ 2 * (C₂ / C₁ + 1)) by field_simp [hη.ne']] at hm2
        linarith only [hm2]
      have hcc : C₂ * C₁⁻¹ ≤ C₂ / C₁ + 1 := by
        have : C₂ * C₁⁻¹ = C₂ / C₁ := by rw [div_eq_mul_inv]
        linarith only [this]
      have h4K : 4 * K₀ ^ 2 * h * (Δ / S) ≤ 4 * K₀ ^ 2 * 1 * (η / (16 * K₀ ^ 2 * (C₂ / C₁ + 1))) := by
        have h1' : h * (Δ / S) ≤ 1 * (η / (16 * K₀ ^ 2 * (C₂ / C₁ + 1))) :=
          mul_le_mul hh1.le hΔS (div_nonneg hΔ_pos.le hS_pos.le) zero_le_one
        have h2' := mul_le_mul_of_nonneg_left h1' (show 0 ≤ 4 * K₀ ^ 2 by positivity)
        linarith only [h2']
      refine (mul_le_mul hcc h4K (by positivity) (by positivity)).trans_eq ?_
      field_simp [show K₀ ≠ 0 by linarith only [hK₀], show C₂ / C₁ + 1 ≠ 0 by positivity]
      ring
    have he4 : (C₂ / C₁) * (8 * η₁ * (CV + 1) ^ 4) ≤ η / 4 := by
      have hη1_bd : η₁ ≤ η / (32 * (C₂ / C₁ + 1) * (CV + 1) ^ 4) := min_le_right _ _
      have hcc : C₂ / C₁ ≤ C₂ / C₁ + 1 := by linarith only []
      have h8 : 8 * η₁ * (CV + 1) ^ 4 ≤
          8 * (η / (32 * (C₂ / C₁ + 1) * (CV + 1) ^ 4)) * (CV + 1) ^ 4 := by
        have hpow : 0 ≤ (CV + 1) ^ 4 := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη1_bd (by norm_num)) hpow
      refine (mul_le_mul hcc h8 (by positivity) (by positivity)).trans_eq ?_
      field_simp [show C₂ / C₁ + 1 ≠ 0 by positivity, show CV + 1 ≠ 0 by positivity]
      ring
    have hδH_1 : (C₂ / C₁) * δ_H ≤ η / 16 := by
      have h1 : δ_H ≤ η / (16 * C₂ * C₁⁻¹ + 1) := (min_le_right _ _).trans (min_le_left _ _)
      have h0 : 0 ≤ C₂ * C₁⁻¹ := by positivity
      calc (C₂ / C₁) * δ_H ≤ C₂ * C₁⁻¹ * (η / (16 * C₂ * C₁⁻¹ + 1)) := by
            rw [show C₂ / C₁ = C₂ * C₁⁻¹ from rfl]; gcongr
        _ ≤ η / 16 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by linarith only [h0]) (by norm_num : (0 : ℝ) < 16)]
            nlinarith only [hη.le, h0]
    have hδH_2 : (Real.exp (2 * |b| * δ_H) - 1) * Real.exp (b * h) ≤ η / 8 := by
      have h1 : δ_H ≤ η / (16 * (|b| + 1) * Real.exp (|b| + 1) + 1) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hE1 : 1 ≤ Real.exp (|b| + 1) := Real.one_le_exp (by linarith only [abs_nonneg b])
      have hM_nn : 0 ≤ (|b| + 1) * Real.exp (|b| + 1) := by positivity
      have hsmall : 2 * |b| * δ_H ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * |b|)
        refine hm.trans ?_
        rw [mul_div_assoc', div_le_one (by linarith only [hM_nn])]
        nlinarith only [abs_nonneg b, hE1, hη_le1]
      have he_sub : Real.exp (2 * |b| * δ_H) - 1 ≤ 2 * |b| * δ_H * Real.exp 1 := by
        have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
          (sub_nonneg.mpr hsmall) (by positivity : 0 ≤ 2 * |b| * δ_H) (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
        have hδ_nn : 0 ≤ 2 * |b| * δ_H := by positivity
        linarith only [hconv, hδ_nn]
      have he_bh : Real.exp (b * h) ≤ Real.exp |b| :=
        Real.exp_le_exp.mpr (by nlinarith only [le_abs_self b, abs_nonneg b, hh0.le, hh1.le])
      calc (Real.exp (2 * |b| * δ_H) - 1) * Real.exp (b * h)
          ≤ (2 * |b| * δ_H * Real.exp 1) * Real.exp |b| := by gcongr
        _ = 2 * |b| * Real.exp (|b| + 1) * δ_H := by rw [Real.exp_add]; ring
        _ ≤ 2 * ((|b| + 1) * Real.exp (|b| + 1)) * (η / (16 * (|b| + 1) * Real.exp (|b| + 1) + 1)) := by
            have h2b : 2 * |b| * Real.exp (|b| + 1) ≤ 2 * ((|b| + 1) * Real.exp (|b| + 1)) := by
              nlinarith only [Real.exp_pos (|b| + 1)]
            exact mul_le_mul h2b h1 hδ_H.le (by positivity)
        _ ≤ η / 8 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by linarith only [hM_nn]) (by norm_num : (0 : ℝ) < 8)]
            nlinarith only [hη.le, hM_nn]
    have htot_err : (Real.exp (2 * |b| * δ_H) - 1) * Real.exp (b * h) +
        (C₂ / C₁) * (δ_H + 8 * η₁ * (CV + 1) ^ 4) +
        C₂ * C₁⁻¹ * (η / (8 * C₂ * C₁⁻¹ + 1) +
          h * (η / (8 * (h + 1) * C₂ * C₁⁻¹ + 1)) +
          4 * K₀ ^ 2 * h * (Δ / S)) ≤ η := by
      rw [mul_add, mul_add, mul_add]
      linarith only [he1, he2, he3, he4, hδH_1, hδH_2, hη.le]
    rw [hx, mul_one] at hA_bd hUA_N ⊢
    linarith only [htri, hA_bd, hUA_N, htot_err, hη_le0]
  -- Differentiate `1 + h * p (D x) ≤ exp (b * h) + C_N * h^2` at `h → 0⁺`
  have hslope : ∀ h : ℝ, 0 < h → h < 1 →
      p (Dop x) ≤ (Real.exp (b * h) - 1) / h + C_N * h := by
    intro h hh0 hh1
    have h1 : 1 + h * p (Dop x) = p (Uop x + h • Dop x) := by
      rw [map_add, map_smul, smul_eq_mul, hpUx]
    have h2 : p (Uop x + h • Dop x) ≤ N (Uop x + h • Dop x) :=
      (le_abs_self _).trans (unitDual_le hN hp _)
    have h3 := hslide h hh0 hh1
    rw [hx, mul_one] at h3
    have h4 : h * p (Dop x) ≤ (Real.exp (b * h) - 1) + C_N * h ^ 2 := by
      linarith only [h1, h2, h3]
    rw [div_add' _ _ _ hh0.ne', le_div_iff₀ hh0]
    nlinarith only [h4]
  have hrhs_lim : Tendsto (fun h : ℝ => (Real.exp (b * h) - 1) / h + C_N * h) (𝓝[>] 0) (𝓝 b) := by
    have hd : HasDerivAt (fun t : ℝ => Real.exp (b * t)) b 0 := by
      have := (Real.hasDerivAt_exp (b * 0)).comp 0 ((hasDerivAt_id 0).const_mul b)
      simpa [Function.comp_def] using this
    have h1 : Tendsto (fun h : ℝ => (Real.exp (b * h) - 1) / h) (𝓝[>] 0) (𝓝 b) := by
      have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
        (nhdsWithin_mono 0 fun _ hx => ne_of_gt (Set.mem_Ioi.mp hx))
      simpa [slope_def_field, Function.comp_def, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using hs
    have h2 : Tendsto (fun h : ℝ => C_N * h) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.const_mul C_N : Tendsto (fun h : ℝ => C_N * h) (𝓝 0) (𝓝 (C_N * 0))).mono_left
        nhdsWithin_le_nhds
    simpa using h1.add h2
  exact ge_of_tendsto hrhs_lim (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
    fun h hh => (hslope h hh.1 hh.2))

lemma contactRate_le_lowerLimit {K : Set (Mode d)} (hM : Model K) {V : Factor d}
    (hInv : Factor.Invariant K V) (hB : Bounded (quotientFast K V)) :
    contactRate K V ≤ lowerLimit K := by
  let _ := Factor.factorNormedSpace V
  let _ : NormedRing V.Op := ContinuousLinearMap.toNormedRing
  let _ : NormedSpace ℝ V.Op := ContinuousLinearMap.toNormedSpace
  by_cases htop : lowerLimit K = ⊤
  · rw [htop]; exact le_top
  have hge_a : slowMax K ≤ lowerLimit K := slowMax_le_lowerLimit hM
  obtain ⟨a, _, _, ha_eq, _, _, _⟩ := slowMax_eq_coe_and_attained hM
  have hne_bot : lowerLimit K ≠ ⊥ := by
    intro h; rw [h, ha_eq] at hge_a; exact absurd hge_a (by simp)
  -- Show `Admissible K V b` for every real `b` with `lowerLimit K < b`
  suffices hmain : ∀ b : ℝ, lowerLimit K < (b : EReal) → Admissible K V b by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    cases c with
    | bot => exact absurd hc (by simp [hne_bot])
    | top => exact le_top
    | coe b => exact iInf_le_of_le b (iInf_le_of_le (hmain b hc) le_rfl)
  intro b hb
  obtain ⟨b₀, hlb₀, hb₀b⟩ := EReal.exists_between_coe_real hb
  have hb₀b' : b₀ < b := EReal.coe_lt_coe_iff.mp hb₀b
  have ha_lt_b₀ : a < b₀ := by
    have : (a : EReal) < (b₀ : EReal) := lt_of_le_of_lt (ha_eq ▸ hge_a) hlb₀
    exact EReal.coe_lt_coe_iff.mp this
  have hb_ge_a : slowMax K ≤ (b : EReal) := by rw [ha_eq]; exact EReal.coe_le_coe_iff.mpr (by linarith)
  -- Extract a sequence `ε_n → 0⁺` with `exponent K (ε_n) < b₀`
  have hfreq : ∃ᶠ ε : ℝ in 𝓝[>] 0, exponent K ε < (b₀ : EReal) :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlb₀
  have hε_seq : ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n < ((n + 1 : ℕ) : ℝ)⁻¹ ∧
      exponent K (ε n) < (b₀ : EReal)) := by
    have h : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < ((n + 1 : ℕ) : ℝ)⁻¹ ∧ exponent K ε < (b₀ : EReal) := by
      intro n
      haveI : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      have hev := Ioo_mem_nhdsGT (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ by positivity)
      obtain ⟨ε, h3, h1, h2⟩ := (hfreq.and_eventually hev).exists
      exact ⟨ε, h1, h2, h3⟩
    exact Classical.axiomOfChoice h
  obtain ⟨ε₀, hε₀⟩ := hε_seq
  have hε₀_lim : Tendsto ε₀ atTop (𝓝 0) :=
    squeeze_zero (fun n => (hε₀ n).1.le) (fun n => (hε₀ n).2.1.le)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  -- Uniform Lemma 4.4 constant (shared by both full words and restricted windows!)
  obtain ⟨K₀, hK₀, hexp_act⟩ := lemma_expand_active_clean hM hInv hB
  have hexp : ∀ (w : Word K) (z : ℝ),
      let S := duration w
      let t := |z| * S
      let Yε := V.induced hInv (Yword_mem_transferAlgebra w z)
      let U0 := V.induced hInv (Yword_mem_transferAlgebra w 0)
      let W0 := V.induced hInv (variation_mem_transferAlgebra w)
      ‖Yε‖ ≤ K₀ * Real.exp (K₀ * t) ∧
      ‖W0‖ ≤ K₀ ^ 2 * S ∧
      ‖Yε - U0‖ ≤ K₀ ^ 2 * t * Real.exp (K₀ * t) ∧
      ‖Yε - U0 - z • W0‖ ≤ K₀ ^ 3 * t ^ 2 * Real.exp (K₀ * t) := by
    intro w z
    have hv : ∀ a ∈ wordToActive w, a.Valid := fun a ha => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact ⟨le_rfl, b.2.property.le, le_rfl⟩
    have h := hexp_act (wordToActive w) hv z
    have hind_congr : ∀ {X Y : Mat d} {hX : X ∈ transferAlgebra K} {hY : Y ∈ transferAlgebra K},
        X = Y → V.induced hInv hX = V.induced hInv hY := fun h => by subst h; rfl
    have h1 : V.induced hInv (activeProduct_mem_transferAlgebra (wordToActive w) z) =
        V.induced hInv (Yword_mem_transferAlgebra w z) :=
      hind_congr (activeProduct_wordToActive w z)
    have h2 : V.induced hInv (activeProduct_mem_transferAlgebra (wordToActive w) 0) =
        V.induced hInv (Yword_mem_transferAlgebra w 0) :=
      hind_congr (activeProduct_wordToActive w 0)
    have h3 : V.induced hInv (activeDeriv_mem_transferAlgebra (wordToActive w)) =
        V.induced hInv (variation_mem_transferAlgebra w) :=
      hind_congr (activeDeriv_wordToActive w)
    simpa only [activeTotal_wordToActive, h1, h2, h3] using h
  obtain ⟨_, MR, _, _, hMR, _, _, hMR_bd, _⟩ := uniform_fast_constants hM
  -- Define `E n` inside compact `K_box`
  let E : ℕ → Set (V.Op × ℝ) := fun n =>
    {p | ∃ w : Word K, ε₀ n * duration w ≤ 1 ∧
      p = (V.induced hInv (Yword_mem_transferAlgebra w (ε₀ n)), ε₀ n * duration w)}
  let K_box : Set (V.Op × ℝ) :=
    Metric.closedBall (0 : V.Op) (K₀ * Real.exp K₀) ×ˢ Set.Icc (0 : ℝ) 1
  have hcb : IsCompact (Metric.closedBall (0 : V.Op) (K₀ * Real.exp K₀)) := by
    have := Factor.factor_proper_op V
    exact isCompact_closedBall _ _
  have hK_box_comp : IsCompact K_box := hcb.prod isCompact_Icc
  have hE_sub : ∀ n, E n ⊆ K_box := by
    rintro n _ ⟨w, ht, rfl⟩
    refine ⟨?_, mul_nonneg (hε₀ n).1.le (duration_nonneg w), ht⟩
    rw [Metric.mem_closedBall]; refine (dist_zero_right _).trans_le ?_
    have hbd := (hexp w (ε₀ n)).1
    simp only [abs_of_pos (hε₀ n).1] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [hK₀])) (by linarith [hK₀]))
  -- Diagonal subsequence extraction for Kuratowski/Hausdorff limit `ℋ`
  obtain ⟨φ, hφ_mono, hdiag⟩ := by
    have := Factor.factor_proper_op V
    exact exists_kuratowski_subseq E
  let ε : ℕ → ℝ := fun k => ε₀ (φ k)
  have hε_pos : ∀ k, 0 < ε k := fun k => (hε₀ (φ k)).1
  have hε_lt : ∀ k, exponent K (ε k) < (b₀ : EReal) := fun k => (hε₀ (φ k)).2.2
  have hε_lim : Tendsto ε atTop (𝓝 0) := hε₀_lim.comp hφ_mono.tendsto_atTop
  let ℋ : Set (V.Op × ℝ) :=
    {p ∈ K_box | ∀ δ > 0, ∀ᶠ k in atTop, ∃ q ∈ E (φ k), dist q p < δ}
  -- (H1): every `p ∈ ℋ` is a limit of completed words along `ε`
  have hH1 : ∀ p ∈ ℋ, ∃ w : ℕ → Word K, (∀ k, ε k * duration (w k) ≤ 1) ∧
      Tendsto (fun k => V.induced hInv (Yword_mem_transferAlgebra (w k) (ε k))) atTop (𝓝 p.1) ∧
      Tendsto (fun k => ε k * duration (w k)) atTop (𝓝 p.2) := by
    intro p hp
    -- Pick threshold `N m` for each `m` so `∀ k ≥ N m, ∃ w, dist < 1/(m+1)`
    have hthr : ∀ m : ℕ, ∃ N : ℕ, ∀ k ≥ N,
        ∃ w : Word K, ε k * duration w ≤ 1 ∧
          dist (V.induced hInv (Yword_mem_transferAlgebra w (ε k)), ε k * duration w) p <
            ((m + 1 : ℕ) : ℝ)⁻¹ := fun m => by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hp.2 ((m + 1 : ℕ) : ℝ)⁻¹ (by positivity))
      exact ⟨N, fun k hk => by obtain ⟨_, ⟨w, hw, rfl⟩, hd⟩ := hN k hk; exact ⟨w, hw, hd⟩⟩
    choose N hN using hthr
    let mkM : ℕ → ℕ := fun k => (Finset.range (k + 1)).filter (fun m => N m ≤ k) |>.max.getD 0
    have hchoice : ∀ k : ℕ, ∃ w : Word K, ε k * duration w ≤ 1 ∧
        (∀ m ≤ k, N m ≤ k →
          dist (V.induced hInv (Yword_mem_transferAlgebra w (ε k)), ε k * duration w) p <
            ((m + 1 : ℕ) : ℝ)⁻¹) := fun k => by
      let S := (Finset.range (k + 1)).filter (fun m => N m ≤ k)
      by_cases hS : S.Nonempty
      · let m₀ := S.max' hS
        have hm₀ : m₀ ∈ S := Finset.max'_mem S hS
        obtain ⟨w, hw, hd⟩ := hN m₀ k (Finset.mem_filter.mp hm₀).2
        refine ⟨w, hw, fun m hm hNm => ?_⟩
        have hle : m ≤ m₀ := Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hNm⟩)
        exact hd.trans_le (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1))
      · exact ⟨[], by simp, fun m hm hNm =>
          (hS ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hNm⟩⟩).elim⟩
    choose w hw hdw using hchoice
    have hlim : Tendsto (fun k => (V.induced hInv (Yword_mem_transferAlgebra (w k) (ε k)),
        ε k * duration (w k))) atTop (𝓝 p) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
      have hm_inv : ((m + 1 : ℕ) : ℝ)⁻¹ < δ := by
        have h1 : δ⁻¹ < (m + 1 : ℕ) := by push_cast; linarith
        exact (inv_lt_comm₀ (by positivity) hδ).mpr h1
      refine ⟨max m (N m), fun k hk => ?_⟩
      exact (hdw k m (le_trans (le_max_left _ _) hk) (le_trans (le_max_right _ _) hk)).trans hm_inv
    exact ⟨w, hw, continuous_fst.tendsto p |>.comp hlim, continuous_snd.tendsto p |>.comp hlim⟩
  -- (H2): uniform one-sided convergence of `E (φ k)` to `ℋ`
  have hH2 : ∀ δ > 0, ∀ᶠ k in atTop, ∀ q ∈ E (φ k), ∃ p ∈ ℋ, dist q p < δ := by
    intro δ hδ
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hbad : ∀ m : ℕ, ∃ k ≥ m, ∃ q ∈ E (φ k), ∀ p ∈ ℋ, δ ≤ dist q p := by
      intro m
      obtain ⟨k, hk, hkm⟩ := (hnot.and_eventually (eventually_ge_atTop m)).exists
      push Not at hk
      exact ⟨k, hkm, hk⟩
    -- Build strictly increasing index sequence `idx`
    have hnext : ∀ m : ℕ, ∃ k, m < k ∧ ∃ q ∈ E (φ k), ∀ p ∈ ℋ, δ ≤ dist q p := fun m => by
      obtain ⟨k, hk, hq⟩ := hbad (m + 1)
      exact ⟨k, by omega, hq⟩
    choose next hnext_gt hnext_q using hnext
    let idx : ℕ → ℕ := Nat.rec (Classical.choose (hbad 0)) (fun _ i => next i)
    have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun n => hnext_gt (idx n)
    have hq_ex : ∀ n, ∃ q ∈ E (φ (idx n)), ∀ p ∈ ℋ, δ ≤ dist q p := fun n => by
      cases n with
      | zero => exact (Classical.choose_spec (hbad 0)).2
      | succ n => exact hnext_q (idx n)
    choose q hqE hq_far using hq_ex
    obtain ⟨p, hpK, ψ, hψ, hplim⟩ := hK_box_comp.tendsto_subseq (fun n => hE_sub (φ (idx n)) (hqE n))
    have hp_freq : ∀ η > 0, ∃ᶠ k in atTop, ∃ r ∈ E (φ k), dist r p < η := by
      intro η hη
      have hev := Metric.tendsto_atTop.mp hplim η hη
      rw [Filter.frequently_atTop]
      intro M
      obtain ⟨N, hN⟩ := hev
      let n := max N M
      refine ⟨idx (ψ n), ?_, q (ψ n), hqE (ψ n), hN n (le_max_left _ _)⟩
      have h1 : n ≤ ψ n := hψ.id_le n
      have h2 : ψ n ≤ idx (ψ n) := hidx_mono.id_le (ψ n)
      omega
    have hpℋ : p ∈ ℋ := ⟨hpK, hdiag p hp_freq⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hplim δ hδ
    exact not_lt_of_ge (hq_far (ψ N) p hpℋ) (hN N le_rfl)
  -- `quotientFast K V × {0} ⊆ ℋ`
  have hS_sub : ∀ U ∈ quotientFast K V, (U, (0 : ℝ)) ∈ ℋ := by
    intro U hU
    refine ⟨⟨?_, le_rfl, zero_le_one⟩, fun δ hδ => ?_⟩
    · rw [Metric.mem_closedBall]; refine (dist_zero_right _).trans_le ?_
      exact quotientFast_norm_le hInv (fun w => by
        have h := (hexp w 0).1
        simp only [abs_zero, zero_mul, mul_zero, Real.exp_zero, mul_one] at h
        have h1 : K₀ ≤ K₀ * Real.exp K₀ :=
          (mul_one K₀).symm.trans_le (mul_le_mul_of_nonneg_left
            (Real.one_le_exp (zero_le_one.trans hK₀)) (zero_le_one.trans hK₀))
        exact h.trans h1) U hU
    · have hball : Metric.ball U (δ / 2) ∈ 𝓝 U := Metric.ball_mem_nhds U (by positivity)
      obtain ⟨_, ⟨w, hw⟩, hdistU⟩ := Metric.mem_closure_iff.mp hU (δ / 2) (by positivity)
      have hU_eq := Factor.induces_unique hw (Factor.induces_induced hInv (Yword_mem_transferAlgebra w 0))
      have hlim_w : Tendsto (fun k => V.induced hInv (Yword_mem_transferAlgebra w (ε k))) atTop
          (𝓝 (V.induced hInv (Yword_mem_transferAlgebra w 0))) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
        have ht_lim : Tendsto (fun k => ε k * duration w) atTop (𝓝 0) := by
          simpa using hε_lim.mul_const (duration w)
        refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
          (show Tendsto (fun k => K₀ ^ 2 * (ε k * duration w) * Real.exp (K₀ * (ε k * duration w)))
            atTop (𝓝 0) by
            have ha : Tendsto (fun k => K₀ ^ 2 * (ε k * duration w)) atTop (𝓝 0) := by
              simpa using ht_lim.const_mul (K₀ ^ 2)
            have hb' : Tendsto (fun k => K₀ * (ε k * duration w)) atTop (𝓝 0) := by
              simpa using ht_lim.const_mul K₀
            have hc : Tendsto (fun k => Real.exp (K₀ * (ε k * duration w))) atTop (𝓝 1) := by
              simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hb'
            simpa using ha.mul hc)
        have h := (hexp w (ε k)).2.2.1
        simpa [abs_of_pos (hε_pos k)] using h
      have ht_lim : Tendsto (fun k => ε k * duration w) atTop (𝓝 0) := by
        simpa using hε_lim.mul_const (duration w)
      filter_upwards [ht_lim.eventually (gt_mem_nhds (lt_min zero_lt_one (by positivity : (0 : ℝ) < δ / 2))),
        Metric.tendsto_nhds.mp hlim_w (δ / 2) (by positivity)] with k hk_t hk_w
      refine ⟨(V.induced hInv (Yword_mem_transferAlgebra w (ε k)), ε k * duration w),
        ⟨w, (hk_t.trans_le (min_le_left _ _)).le, rfl⟩, ?_⟩
      change max (dist _ U) (dist _ 0) < δ
      refine max_lt ?_ ?_
      · calc dist (V.induced hInv (Yword_mem_transferAlgebra w (ε k))) U
            ≤ dist _ (V.induced hInv (Yword_mem_transferAlgebra w 0)) +
              dist (V.induced hInv (Yword_mem_transferAlgebra w 0)) U := dist_triangle _ _ _
          _ < δ / 2 + δ / 2 := add_lt_add hk_w (by rwa [← hU_eq, dist_comm])
          _ = δ := add_halves δ
      · rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hε_pos k).le (duration_nonneg w))]
        have := hk_t.trans_le (min_le_right 1 (δ / 2))
        linarith
  -- Define `Tset := ℋ ∪ {(L_i(t)^V, t) | i ∈ K, t > 0}` and apply `lemma_norm`
  let Tset : Set (V.Op × ℝ) :=
    ℋ ∪ {p | ∃ (i : Mode d) (hi : i ∈ K) (t : ℝ) (ht : 0 < t),
      p = (V.induced hInv (L_mem_transferAlgebra hM hi ht.le), t)}
  -- Simultaneous approximation helper for any factor in `Tset`
  have hT_approx : ∀ p ∈ Tset, ∃ w : ℕ → Word K,
      Tendsto (fun k => V.induced hInv (Yword_mem_transferAlgebra (w k) (ε k))) atTop (𝓝 p.1) ∧
      Tendsto (fun k => ε k * duration (w k)) atTop (𝓝 p.2) := by
    rintro p (hpℋ | ⟨i, hi, t, ht, rfl⟩)
    · obtain ⟨w, _, h1, h2⟩ := hH1 p hpℋ; exact ⟨w, h1, h2⟩
    · refine ⟨fun k => [(⟨i, hi⟩, ⟨t / ε k, div_pos ht (hε_pos k)⟩)], ?_, ?_⟩
      · have hlim_mat : Tendsto (fun k => Yword [(⟨i, hi⟩, ⟨t / ε k, div_pos ht (hε_pos k)⟩)] (ε k))
            atTop (𝓝 (L i t)) := by
          rw [Metric.tendsto_nhds]
          intro η hη
          obtain ⟨δ, hδ, hsl⟩ := single_dwell_slow_limit hM ht (by positivity : 0 < η / (MR + 1)) (H := t)
          filter_upwards [hε_lim.eventually (gt_mem_nhds hδ)] with k hk
          have heq : Yword [(⟨i, hi⟩, ⟨t / ε k, div_pos ht (hε_pos k)⟩)] (ε k) - L i t =
              R i * (exp (t • physical (ε k) i) - J i * exp (t • M i) * q i) := by
            rw [Yword_singleton_eq_phys (hε_pos k).ne', mul_div_cancel₀ _ (hε_pos k).ne', L]
            simp [mul_sub, Matrix.mul_assoc]
          rw [dist_eq_norm, heq]
          calc ‖R i * _‖ ≤ ‖R i‖ * ‖_‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ MR * ‖_‖ := mul_le_mul_of_nonneg_right (hMR_bd i hi) (norm_nonneg _)
            _ < (MR + 1) * (η / (MR + 1)) := by
                have := hsl (ε k) (hε_pos k) hk i hi t ⟨le_rfl, le_rfl⟩
                have hpos_d : 0 < η / (MR + 1) := by positivity
                nlinarith [norm_nonneg (exp (t • physical (ε k) i) - J i * exp (t • M i) * q i), hMR]
            _ = η := mul_div_cancel₀ _ (by positivity)
        exact Factor.induces_tendsto hInv
          (fun k => Yword_mem_transferAlgebra [(⟨i, hi⟩, ⟨t / ε k, div_pos ht (hε_pos k)⟩)] (ε k))
          (L_mem_transferAlgebra hM hi ht.le) hlim_mat
          (fun k => Factor.induces_induced hInv
            (Yword_mem_transferAlgebra [(⟨i, hi⟩, ⟨t / ε k, div_pos ht (hε_pos k)⟩)] (ε k)))
          (Factor.induces_induced hInv (L_mem_transferAlgebra hM hi ht.le))
      · refine (tendsto_const_nhds : Tendsto (fun _ : ℕ => t) atTop (𝓝 t)).congr fun k => ?_
        simp only [duration, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact (mul_div_cancel₀ t (hε_pos k).ne').symm
  -- Product approximation helper for any list in `Tset`
  have hlist_approx : ∀ l : List (V.Op × ℝ), (∀ p ∈ l, p ∈ Tset) →
      ∃ w : ℕ → Word K,
        Tendsto (fun k => V.induced hInv (Yword_mem_transferAlgebra (w k) (ε k))) atTop
          (𝓝 (l.map Prod.fst).prod) ∧
        Tendsto (fun k => ε k * duration (w k)) atTop (𝓝 (l.map Prod.snd).sum) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨fun _ => [], ?_, by simp⟩
      have h1 : ∀ k, V.induced hInv (Yword_mem_transferAlgebra ([] : Word K) (ε k)) = 1 :=
        fun k => Factor.induces_unique (Factor.induces_induced hInv _)
          (by simpa [Yword] using Factor.induces_one)
      simpa [h1] using tendsto_const_nhds
    | cons p rest ih =>
      intro hl
      obtain ⟨w₁, h1o, h1t⟩ := hT_approx p (hl p List.mem_cons_self)
      obtain ⟨w₂, h2o, h2t⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      refine ⟨fun k => w₂ k ++ w₁ k, ?_, ?_⟩
      · have hmul : ∀ k, V.induced hInv (Yword_mem_transferAlgebra (w₂ k ++ w₁ k) (ε k)) =
            V.induced hInv (Yword_mem_transferAlgebra (w₁ k) (ε k)) *
            V.induced hInv (Yword_mem_transferAlgebra (w₂ k) (ε k)) := fun k =>
          Factor.induces_unique (Factor.induces_induced hInv _) (by
            rw [Yword, product_append]
            exact Factor.induces_mul (Factor.induces_induced hInv _) (Factor.induces_induced hInv _))
        have hmul_lim : Tendsto (fun k =>
            V.induced hInv (Yword_mem_transferAlgebra (w₁ k) (ε k)) *
            V.induced hInv (Yword_mem_transferAlgebra (w₂ k) (ε k))) atTop
            (𝓝 (p.1 * (rest.map Prod.fst).prod)) :=
          ((Factor.factor_continuous_mul V).tendsto (p.1, (rest.map Prod.fst).prod)).comp
            (h1o.prodMk_nhds h2o)
        exact hmul_lim.congr fun k => (hmul k).symm
      · simpa [duration_append, mul_add, add_comm] using h2t.add h1t
  -- Verify all 4 hypotheses of `lemma_norm`
  have hT_nn : ∀ p ∈ Tset, 0 ≤ p.2 := by
    rintro p (hpℋ | ⟨_, _, t, ht, rfl⟩)
    · exact hpℋ.1.2.1
    · exact ht.le
  have hT_short : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ l : List (V.Op × ℝ), (∀ p ∈ l, p ∈ Tset) →
      (l.map Prod.snd).sum ≤ 1 → ‖(l.map Prod.fst).prod‖ ≤ C₀ := by
    refine ⟨K₀ * Real.exp K₀, one_le_mul_of_one_le_of_one_le hK₀ (Real.one_le_exp (by linarith)),
      fun l hl hsum => ?_⟩
    obtain ⟨w, hwo, hwt⟩ := hlist_approx l hl
    refine le_of_tendsto_of_tendsto (continuous_norm.tendsto _ |>.comp hwo)
      (show Tendsto (fun k => K₀ * Real.exp (K₀ * max 1 (ε k * duration (w k)))) atTop
          (𝓝 (K₀ * Real.exp K₀)) by
        have hmax : Tendsto (fun k => max 1 (ε k * duration (w k))) atTop (𝓝 1) := by
          simpa [max_eq_left hsum] using (tendsto_const_nhds (x := (1 : ℝ))).max hwt
        have hexp_lim : Tendsto (fun k => Real.exp (K₀ * max 1 (ε k * duration (w k)))) atTop
            (𝓝 (Real.exp K₀)) := by
          simpa [Function.comp_def] using (Real.continuous_exp.tendsto K₀).comp
            (by simpa using hmax.const_mul K₀)
        simpa using hexp_lim.const_mul K₀)
      (Eventually.of_forall fun k => ?_)
    have hbd := (hexp (w k) (ε k)).1
    simp only [abs_of_pos (hε_pos k)] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hK₀)))
      (zero_le_one.trans hK₀))
  have hT_long : ∀ c : ℝ, b₀ < c → ∃ Cc : ℝ, 1 ≤ Cc ∧ ∀ p ∈ Tset, 1 ≤ p.2 →
      Real.exp (-c * p.2) * ‖p.1‖ ≤ Cc := by
    intro c hc
    have hcr : slowMax K < (c : EReal) := by
      rw [ha_eq]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨Ce, δe, hCe, hδe, hexp_s⟩ := single_dwell_exp_bound hM hcr
    refine ⟨max 1 (max (K₀ * Real.exp (K₀ + |c|)) (MR * Ce)), le_max_left _ _, ?_⟩
    rintro p (hpℋ | ⟨i, hi, t, ht, rfl⟩) h1
    · have hp1 : p.2 = 1 := le_antisymm hpℋ.1.2.2 h1
      have hpn : ‖p.1‖ ≤ K₀ * Real.exp K₀ := by
        have := hpℋ.1.1; rw [Metric.mem_closedBall] at this
        exact (dist_zero_right p.1).symm.trans_le this
      rw [hp1, mul_one]
      calc Real.exp (-c) * ‖p.1‖ ≤ Real.exp |c| * (K₀ * Real.exp K₀) := by
            gcongr; exact neg_le_abs c
        _ = K₀ * Real.exp (K₀ + |c|) := by rw [Real.exp_add]; ring
        _ ≤ _ := (le_max_left _ _).trans (le_max_right _ _)
    · have hL_n : ‖L i t‖ ≤ MR * Ce * Real.exp (c * t) := by
        have hlim : Tendsto (fun k => R i * exp (t • physical (ε k) i)) atTop (𝓝 (L i t)) := by
          rw [Metric.tendsto_nhds]
          intro η hη
          obtain ⟨δ, hδ, hsl⟩ := single_dwell_slow_limit hM ht (by positivity : 0 < η / (MR + 1)) (H := t)
          filter_upwards [hε_lim.eventually (gt_mem_nhds hδ)] with k hk
          rw [dist_eq_norm, show R i * exp (t • physical (ε k) i) - L i t =
              R i * (exp (t • physical (ε k) i) - J i * exp (t • M i) * q i) by
              simp [L, mul_sub, Matrix.mul_assoc]]
          calc ‖R i * _‖ ≤ ‖R i‖ * ‖_‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ MR * ‖_‖ := mul_le_mul_of_nonneg_right (hMR_bd i hi) (norm_nonneg _)
            _ < (MR + 1) * (η / (MR + 1)) := by
                have := hsl (ε k) (hε_pos k) hk i hi t ⟨le_rfl, le_rfl⟩
                have hpos_d : 0 < η / (MR + 1) := by positivity
                nlinarith [norm_nonneg (exp (t • physical (ε k) i) - J i * exp (t • M i) * q i), hMR]
            _ = η := mul_div_cancel₀ _ (by positivity)
        refine le_of_tendsto (continuous_norm.tendsto _ |>.comp hlim) ?_
        filter_upwards [hε_lim.eventually (gt_mem_nhds hδe)] with k hk
        calc ‖R i * exp (t • physical (ε k) i)‖
            ≤ ‖R i‖ * ‖exp (t • physical (ε k) i)‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ MR * (Ce * Real.exp (c * t)) :=
              mul_le_mul (hMR_bd i hi) (hexp_s (ε k) (hε_pos k) hk i hi t ht.le)
                (norm_nonneg _) (by positivity)
          _ = MR * Ce * Real.exp (c * t) := by ring
      have hind := (Factor.norm_le_of_induces (Factor.induces_induced hInv
        (L_mem_transferAlgebra hM hi ht.le))).trans hL_n
      calc Real.exp (-c * t) * ‖V.induced hInv (L_mem_transferAlgebra hM hi ht.le)‖
          ≤ Real.exp (-c * t) * (MR * Ce * Real.exp (c * t)) := by gcongr
        _ = MR * Ce * (Real.exp (-c * t) * Real.exp (c * t)) := by ring
        _ = MR * Ce := by rw [← Real.exp_add]; simp
        _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _)
  have hT_rad : ∀ l : List (V.Op × ℝ), (∀ p ∈ l, p ∈ Tset) →
      gelfandRadius (l.map Prod.fst).prod ≤ Real.exp (b₀ * (l.map Prod.snd).sum) := by
    intro l hl
    have hsum_nn : 0 ≤ (l.map Prod.snd).sum := List.sum_nonneg fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hT_nn p (hl p hp)
    by_cases h0 : (l.map Prod.snd).sum = 0
    · rw [h0, mul_zero, Real.exp_zero]
      have hpow_le : ∀ m : ℕ, ‖((l.map Prod.fst).prod) ^ m‖ ≤ K₀ * Real.exp K₀ := fun m => by
        have hrep : ((l.map Prod.fst).prod) ^ m = ((List.replicate m l).flatten.map Prod.fst).prod := by
          clear h0 hsum_nn
          induction m with
          | zero => simp
          | succ m ih =>
            simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append,
              pow_succ', ih]
        have hmem_rep : ∀ p ∈ (List.replicate m l).flatten, p ∈ Tset := fun p hp => by
          rw [List.mem_flatten] at hp
          obtain ⟨l', hl', hp'⟩ := hp
          rw [List.eq_of_mem_replicate hl'] at hp'
          exact hl p hp'
        have hsum_rep : ((List.replicate m l).flatten.map Prod.snd).sum ≤ 1 := by
          have heq : ((List.replicate m l).flatten.map Prod.snd).sum =
              (m : ℝ) * (l.map Prod.snd).sum := by
            clear h0 hsum_nn hrep hmem_rep
            induction m with
            | zero => simp
            | succ m ih =>
              rw [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append, ih]
              simp only [Nat.cast_add, Nat.cast_one]
              ring
          rw [heq, h0, mul_zero]; exact zero_le_one
        rw [hrep]
        obtain ⟨w, hwo, hwt⟩ := hlist_approx ((List.replicate m l).flatten) hmem_rep
        refine le_of_tendsto_of_tendsto (continuous_norm.tendsto _ |>.comp hwo)
          (show Tendsto (fun k => K₀ * Real.exp (K₀ * max 1 (ε k * duration (w k)))) atTop
              (𝓝 (K₀ * Real.exp K₀)) by
            have hmax : Tendsto (fun k => max 1 (ε k * duration (w k))) atTop (𝓝 1) := by
              have h := (tendsto_const_nhds (x := (1 : ℝ))).max hwt
              rwa [max_eq_left hsum_rep] at h
            have hexp_lim : Tendsto (fun k => Real.exp (K₀ * max 1 (ε k * duration (w k)))) atTop
                (𝓝 (Real.exp K₀)) := by
              simpa [Function.comp_def] using (Real.continuous_exp.tendsto K₀).comp
                (by simpa using hmax.const_mul K₀)
            simpa using hexp_lim.const_mul K₀)
          (Eventually.of_forall fun k => by
            have hbd := (hexp (w k) (ε k)).1
            simp only [abs_of_pos (hε_pos k)] at hbd
            exact hbd.trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hK₀)))
              (zero_le_one.trans hK₀)))
      have hC_lim : Tendsto (fun m : ℕ => (K₀ * Real.exp K₀) ^ ((m : ℝ)⁻¹)) atTop (𝓝 1) := by
        have h0' : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa [Function.comp_def] using ((continuousAt_const (y := K₀ * Real.exp K₀)).rpow
          continuousAt_id (Or.inl (by positivity))).tendsto.comp h0'
      refine le_of_tendsto_of_tendsto (tendsto_gelfandRadius (l.map Prod.fst).prod) hC_lim
        (Eventually.of_forall fun m => Real.rpow_le_rpow (norm_nonneg _) (hpow_le m)
          (inv_nonneg.mpr (Nat.cast_nonneg m)))
    · have hpos : 0 < (l.map Prod.snd).sum := lt_of_le_of_ne hsum_nn (Ne.symm h0)
      by_contra! hgt
      haveI : Nontrivial V.Space := nontrivial_factor_space V
      obtain ⟨w, hwo, hwt⟩ := hlist_approx l hl
      obtain ⟨b₁, hb₁_lt, hb₁_gt⟩ : ∃ b₁ : ℝ, b₀ < b₁ ∧
          Real.exp (b₁ * (l.map Prod.snd).sum) < gelfandRadius (l.map Prod.fst).prod := by
        have hlog : b₀ * (l.map Prod.snd).sum < Real.log (gelfandRadius (l.map Prod.fst).prod) := by
          rw [← Real.exp_lt_exp, Real.exp_log (lt_trans (Real.exp_pos _) hgt)]
          exact hgt
        let b₁ := (b₀ + Real.log (gelfandRadius (l.map Prod.fst).prod) / (l.map Prod.snd).sum) / 2
        refine ⟨b₁, ?_, ?_⟩
        · have : b₀ < Real.log (gelfandRadius (l.map Prod.fst).prod) / (l.map Prod.snd).sum :=
            (lt_div_iff₀ hpos).mpr hlog
          simp only [b₁]; linarith
        · have hlt : b₀ < Real.log (gelfandRadius (l.map Prod.fst).prod) / (l.map Prod.snd).sum :=
            (lt_div_iff₀ hpos).mpr hlog
          have h1 : b₁ * (l.map Prod.snd).sum < Real.log (gelfandRadius (l.map Prod.fst).prod) := by
            have h2 : b₁ < Real.log (gelfandRadius (l.map Prod.fst).prod) / (l.map Prod.snd).sum := by
              simp only [b₁]; linarith
            exact (lt_div_iff₀ hpos).mp h2
          have := Real.exp_lt_exp.mpr h1
          rwa [Real.exp_log (lt_trans (Real.exp_pos _) hgt)] at this
      have hnhd := SwitchedDAE.radius_lower hb₁_gt
      have hev_r : ∀ᶠ k in atTop,
          Real.exp (b₁ * (ε k * duration (w k))) <
            gelfandRadius (V.induced hInv (Yword_mem_transferAlgebra (w k) (ε k))) := by
        have hlt_lim : Tendsto (fun k => Real.exp (b₁ * (ε k * duration (w k)))) atTop
            (𝓝 (Real.exp (b₁ * (l.map Prod.snd).sum))) :=
          (Real.continuous_exp.tendsto _).comp (by simpa using hwt.const_mul b₁)
        -- Use midpoint between `exp (b₁ * sum)` and `gelfandRadius`
        let mid := (Real.exp (b₁ * (l.map Prod.snd).sum) + gelfandRadius (l.map Prod.fst).prod) / 2
        have hm1 : Real.exp (b₁ * (l.map Prod.snd).sum) < mid := by simp only [mid]; linarith
        have hm2 : mid < gelfandRadius (l.map Prod.fst).prod := by simp only [mid]; linarith
        filter_upwards [hwo.eventually (SwitchedDAE.radius_lower hm2),
          hlt_lim.eventually (gt_mem_nhds hm1)] with k h1 h2
        exact h2.trans h1
      have hev_t : ∀ᶠ k in atTop, 0 < ε k * duration (w k) := hwt.eventually (lt_mem_nhds hpos)
      obtain ⟨k, hkr, hkt⟩ := (hev_r.and hev_t).exists
      have hgr_full : Real.exp (b₁ * (ε k * duration (w k))) ≤
          gelfandRadius (toCLM (Yword (w k) (ε k))) :=
        hkr.le.trans (Factor.gelfandRadius_le_of_induces (Factor.induces_induced hInv _))
      have hper : (b₁ : EReal) ≤ exponent K (ε k) := by
        have hsw : product (physical (ε k)) (scaleWord (ε k) (hε_pos k) (w k)) = Yword (w k) (ε k) :=
          product_physical_scaleWord (ε k) (hε_pos k) (w k)
        have hdur_sw : duration (scaleWord (ε k) (hε_pos k) (w k)) = ε k * duration (w k) :=
          duration_scaleWord (ε k) (hε_pos k) (w k)
        have h1 := periodic_word_le_exponent hM.2.1 (ε := ε k) (scaleWord (ε k) (hε_pos k) (w k))
          (by rw [hdur_sw]; exact hkt)
        have h2 : (b₁ : EReal) ≤
            ((ENNReal.ofReal (gelfandRadius (toCLM (product (physical (ε k))
              (scaleWord (ε k) (hε_pos k) (w k)))))).log / (duration (scaleWord (ε k) (hε_pos k) (w k)) : EReal)) := by
          rw [hsw, hdur_sw]
          exact (SwitchedDAE.le_log_rate hkt).mpr (ENNReal.ofReal_le_ofReal hgr_full)
        exact h2.trans h1
      have hcontra := lt_of_le_of_lt hper (hε_lt k)
      exact not_lt_of_ge (EReal.coe_le_coe_iff.mpr hb₁_lt.le) hcontra
  haveI : Nontrivial V.Space := nontrivial_factor_space V
  obtain ⟨N, hN0, hNpos, hNtri, hNsmul, ⟨C₁, C₂, hC₁, hC₂, hequiv⟩, hN_T⟩ :=
    lemma_norm hT_nn hT_short hT_long hT_rad hb₀b'
  have hN : IsNormOn V N := ⟨hN0, hNpos, hNtri, hNsmul⟩
  have hN_nn : ∀ x, 0 ≤ N x := fun x => (mul_nonneg hC₁.le (norm_nonneg x)).trans (hequiv x).1
  have hN_H : ∀ p ∈ ℋ, ∀ x, N (p.1 x) ≤ Real.exp (b * p.2) * N x :=
    fun p hp x => hN_T p (Or.inl hp) x
  -- Build Admissible K V b!
  refine ⟨hb_ge_a, N, hN, ?_, ?_, ?_⟩
  · -- U_i(s)^V is N-nonexpansive (since `(U_i(s)^V, 0) ∈ ℋ`)
    intro i hi s hs
    refine ⟨V.induced hInv (U_mem_transferAlgebra hi s), Factor.induces_induced hInv _, fun x => ?_⟩
    have hmem : (V.induced hInv (U_mem_transferAlgebra hi s), (0 : ℝ)) ∈ ℋ :=
      hS_sub _ (U_induced_mem_quotientFast hInv hi hs)
    simpa using hN_H _ hmem x
  · -- L_i(t)^V has N-norm ≤ exp (b * t)
    intro i hi t ht
    refine ⟨V.induced hInv (L_mem_transferAlgebra hM hi ht), Factor.induces_induced hInv _, fun x => ?_⟩
    rcases eq_or_lt_of_le ht with rfl | htpos
    · have hmem : (V.induced hInv (L_mem_transferAlgebra hM hi le_rfl), (0 : ℝ)) ∈ ℋ :=
        hS_sub _ (L0_induced_mem_quotientFast hM hInv hi)
      simpa using hN_H _ hmem x
    · exact hN_T _ (Or.inr ⟨i, hi, t, htpos, rfl⟩) x
  · -- Contact inequality via discrete-block sliding window (`Lemma 4.5`)
    exact contact_ineq_of_kuratowski_norm hM hInv hB hK₀ hexp_act hexp hε_pos hε_lim
      (fun δ hδ => (hH2 δ hδ).mono fun k hk w hw => hk _ ⟨w, hw, rfl⟩)
      hN hC₁ hC₂ hequiv hN_H

/-! ### Whole-space uniform bound and equality under `Bounded (fastSet K)` -/

/-- For any `r > contactRate K (whole hd)`, the system obeys `UniformBound K r`
(needed by Theorem 1.3 as well as Theorem 4.3). -/
lemma uniformBound_of_gt_contactRate {K : Set (Mode d)} (hM : Model K)
    (hB_fast : Bounded (fastSet K)) {r : ℝ}
    (hr : contactRate K (whole hM.1) < (r : EReal)) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ t : ℝ, 0 ≤ t → ∀ X : Mat d, Observed K ε t X → ‖X‖ ≤ c * Real.exp (r * t) := by
  have hInv := whole_invariant (K := K) hM.1
  have hB_q := whole_bounded_quotientFast hM.1 hB_fast
  obtain ⟨c₁, δ₁, hc₁, hδ₁, hword⟩ := upper_word_bound hM hInv hB_q hr
  have hsr : slowMax K < (r : EReal) := lt_of_le_of_lt (slowMax_le_contactRate (whole hM.1)) hr
  obtain ⟨c₂, δ₂, hc₂, hδ₂, hflow⟩ := single_dwell_exp_bound hM hsr
  refine ⟨c₂ * c₁, min δ₁ δ₂, mul_pos hc₂ hc₁, lt_min hδ₁ hδ₂, fun ε hε0 hεδ t _ X hX => ?_⟩
  obtain ⟨w, j, hj, u, hu, hdur, rfl⟩ := hX
  let wf : Word K := scaleWord ε⁻¹ (inv_pos.mpr hε0) w
  have hwf_prod : Yword wf ε = product (physical ε) w := by
    have heq : ∀ v : Word K, product (fun i => F i + ε • G i) (scaleWord ε⁻¹ (inv_pos.mpr hε0) v) =
        product (physical ε) v := fun v => by
      have h := product_physical_scaleWord ε hε0 (scaleWord ε⁻¹ (inv_pos.mpr hε0) v)
      have hcancel : scaleWord ε hε0 (scaleWord ε⁻¹ (inv_pos.mpr hε0) v) = v := by
        clear h
        induction v with
        | nil => simp [scaleWord]
        | cons a rest ih =>
          rcases a with ⟨a1, ⟨a2, ha2⟩⟩
          simp only [scaleWord, List.map_cons]
          refine congrArg₂ List.cons ?_ ih
          exact congrArg (fun x => (a1, x)) (Subtype.ext (by simp [← mul_assoc, mul_inv_cancel₀ hε0.ne']))
      rw [hcancel] at h
      exact h.symm
    exact heq w
  have hwf_dur : ε * duration wf = duration w := by
    rw [duration_scaleWord ε⁻¹ (inv_pos.mpr hε0), ← mul_assoc, mul_inv_cancel₀ hε0.ne', one_mul]
  obtain ⟨T, hT, hTn⟩ := hword ε hε0 (hεδ.trans_le (min_le_left _ _)) wf
  rw [hwf_prod] at hT
  rw [mul_assoc, hwf_dur] at hTn
  have hprod_n : ‖product (physical ε) w‖ ≤ c₁ * Real.exp (r * duration w) := by
    rwa [← whole_norm_eq hM.1 hT]
  have htail_n : ‖exp (u • physical ε j)‖ ≤ c₂ * Real.exp (r * u) :=
    hflow ε hε0 (hεδ.trans_le (min_le_right _ _)) j hj u hu
  calc ‖exp (u • physical ε j) * product (physical ε) w‖
      ≤ ‖exp (u • physical ε j)‖ * ‖product (physical ε) w‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (c₂ * Real.exp (r * u)) * (c₁ * Real.exp (r * duration w)) := by gcongr
    _ = c₂ * c₁ * Real.exp (r * t) := by
        rw [← hdur, mul_add, Real.exp_add]; ring

lemma upperLimit_le_contactRate_whole {K : Set (Mode d)} (hM : Model K)
    (hB_fast : Bounded (fastSet K)) :
    upperLimit K ≤ contactRate K (whole hM.1) := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  cases c with
  | bot =>
    have := lt_of_le_of_lt (slowMax_le_contactRate (whole hM.1)) hc
    obtain ⟨a, _, _, ha_eq, _, _, _⟩ := slowMax_eq_coe_and_attained hM
    rw [ha_eq] at this; exact absurd this (by simp)
  | top => exact le_top
  | coe r =>
    obtain ⟨c₀, δ₀, hc₀, hδ₀, hub⟩ := uniformBound_of_gt_contactRate hM hB_fast hc
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
    refine exponent_le_of_bound (C := c₀) hc₀ fun t ht X hX => hub ε hε.1 hε.2 t ht X hX

/-- Full proof of Theorem 4.3 (`statement_4_3`). -/
theorem proof_4_3 : statement_4_3 := by
  intro d K hM _
  refine ⟨fun V hInv hB => ?_, fun hB_fast => ?_⟩
  · exact ⟨slowMax_le_contactRate V,
           contactRate_lt_top hM hInv hB,
           contactRate_le_lowerLimit hM hInv hB,
           fun r hr => upper_word_bound hM hInv hB hr⟩
  · have hInv := whole_invariant (K := K) hM.1
    have hB_q := whole_bounded_quotientFast hM.1 hB_fast
    have h1 : contactRate K (whole hM.1) ≤ lowerLimit K := contactRate_le_lowerLimit hM hInv hB_q
    have h2 : lowerLimit K ≤ upperLimit K := liminf_le_limsup_exponent
    have h3 : upperLimit K ≤ contactRate K (whole hM.1) := upperLimit_le_contactRate_whole hM hB_fast
    exact ⟨le_antisymm h2 (h3.trans h1), le_antisymm h3 (h1.trans h2)⟩

end ImpulsiveProof

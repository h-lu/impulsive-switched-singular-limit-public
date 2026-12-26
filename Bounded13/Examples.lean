module
public import Bounded13.Comparison
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Strictness examples for Theorem 1.3 (Examples 5.4 and 5.2)

- `example_5_4`: `d = 3`, single mode with cyclic permutation reset, `bar K ≤ -1 < 0 ≤ tilde K`.
- `example_5_2`: `d = 2`, two modes with no reset (`R = 1`), `tilde K ≤ -1/2 < 0 ≤ l`.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace ImpulsiveProof

/-! ### Helper: row/column selectors, ODE uniqueness, `1×1` helpers, entry norm bound -/

private lemma slowRows_mul_apply {d : ℕ} {i : Mode d} {n : ℕ} (X : Rect d n)
    (a : Fin (ell i)) (b : Fin n) :
    (slowRows i * X) a b = X (Fin.castLE (Nat.le_of_lt_succ i.1.isLt) a) b := by
  simp [slowRows, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]

private lemma mul_slowRows_transpose_apply {d : ℕ} {i : Mode d} {m : ℕ} (X : Rect m d)
    (a : Fin m) (b : Fin (ell i)) :
    (X * (slowRows i).transpose) a b = X a (Fin.castLE (Nat.le_of_lt_succ i.1.isLt) b) := by
  simp [slowRows, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.one_apply]

private lemma fastRows_mul_apply {d : ℕ} {i : Mode d} {n : ℕ} (X : Rect d n)
    (a : Fin (d - ell i)) (b : Fin n) :
    (fastRows i * X) a b = X ⟨ell i + a.val, by omega⟩ b := by
  simp [fastRows, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]

private lemma mul_fastRows_transpose_apply {d : ℕ} {i : Mode d} {m : ℕ} (X : Rect m d)
    (a : Fin m) (b : Fin (d - ell i)) :
    (X * (fastRows i).transpose) a b = X a ⟨ell i + b.val, by omega⟩ := by
  simp [fastRows, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.one_apply]

private lemma fastRows_transpose_mul_apply {d : ℕ} {i : Mode d} {n : ℕ} (X : Rect (d - ell i) n)
    (a : Fin d) (b : Fin n) :
    ((fastRows i).transpose * X) a b =
      if h : ell i ≤ a.val then X ⟨a.val - ell i, by have := a.isLt; omega⟩ b else 0 := by
  simp only [fastRows, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Matrix.one_apply, id_eq]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a.val - ell i, by have := a.isLt; omega⟩]
    · simp [show (⟨ell i + (a.val - ell i), by have := a.isLt; omega⟩ : Fin d) = a from
        Fin.ext (by dsimp; omega)]
    · intro k _ hk
      have hne : (⟨ell i + k.val, by have := k.isLt; omega⟩ : Fin d) ≠ a := fun heq =>
        hk (Fin.ext (by have := congrArg Fin.val heq; dsimp at this ⊢; omega))
      simp [hne]
    · intro hn; exact (hn (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun k _ => ?_
    have hne : (⟨ell i + k.val, by have := k.isLt; omega⟩ : Fin d) ≠ a := fun heq =>
      h (by have := congrArg Fin.val heq; dsimp at this; omega)
    simp [hne]

private lemma slowRows_transpose_mul_apply {d : ℕ} {i : Mode d} {n : ℕ} (X : Rect (ell i) n)
    (a : Fin d) (b : Fin n) :
    ((slowRows i).transpose * X) a b =
      if h : a.val < ell i then X ⟨a.val, h⟩ b else 0 := by
  simp only [slowRows, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Matrix.one_apply, id_eq]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a.val, h⟩]
    · simp [show Fin.castLE (Nat.le_of_lt_succ i.1.isLt) ⟨a.val, h⟩ = a from Fin.ext rfl]
    · intro k _ hk
      have hne : Fin.castLE (Nat.le_of_lt_succ i.1.isLt) k ≠ a := fun heq =>
        hk (Fin.ext (by have := congrArg Fin.val heq; exact this))
      simp [hne]
    · intro hn; exact (hn (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun k _ => ?_
    have hne : Fin.castLE (Nat.le_of_lt_succ i.1.isLt) k ≠ a := fun heq =>
      h (by have := congrArg Fin.val heq; dsimp at this; have := k.isLt; omega)
    simp [hne]

private lemma mat_exp_eq_of_ode {n : ℕ} [NeZero n] (A : Mat n) (Φ : ℝ → Mat n)
    (h0 : Φ 0 = 1) (hd : ∀ t, HasDerivAt Φ (A * Φ t) t) (t : ℝ) :
    exp (t • A) = Φ t := by
  let g : ℝ → Mat n := fun s => exp ((-s) • A) * Φ s
  have hg_d : ∀ s : ℝ, HasDerivAt g 0 s := fun s => by
    have h1 : HasDerivAt (fun r : ℝ => exp ((-r) • A)) (exp ((-s) • A) * (-A)) s := by
      have ha := (hasDerivAt_exp_smul_right A (-s)).scomp s (hasDerivAt_id s).neg
      have hb : (-1 : ℝ) • (exp ((-s) • A) * A) = exp ((-s) • A) * (-A) := by
        simp
      simpa only [Function.comp_def, hb] using ha
    have hmul := h1.mul (hd s)
    have hz : exp ((-s) • A) * (-A) * Φ s + exp ((-s) • A) * (A * Φ s) = 0 := by
      simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [hz] at hmul
    exact hmul
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero (fun s => (hg_d s).differentiableAt)
    (fun s => (hg_d s).deriv) t 0
  have hg0 : g 0 = 1 := by simp [g, h0]
  rw [hg0] at hconst
  calc exp (t • A) = exp (t • A) * 1 := (Matrix.mul_one _).symm
    _ = exp (t • A) * (exp ((-t) • A) * Φ t) := by rw [← hconst]
    _ = (exp (t • A) * exp ((-t) • A)) * Φ t := by rw [Matrix.mul_assoc]
    _ = 1 * Φ t := by rw [mat_exp_mul_neg]
    _ = Φ t := Matrix.one_mul _

private lemma mat1_exp (a : ℝ) : exp (Matrix.of ![![a]]) = Matrix.of ![![Real.exp a]] := by
  have h := mat_exp_eq_of_ode (Matrix.of ![![a]]) (fun t => Matrix.of ![![Real.exp (t * a)]])
    (by ext i j; fin_cases i; fin_cases j; simp)
    (fun t => by
      have he : HasDerivAt (fun r : ℝ => Real.exp (r * a)) (a * Real.exp (t * a)) t := by
        have := (Real.hasDerivAt_exp (t * a)).comp t ((hasDerivAt_id t).mul_const a)
        simpa [Function.comp_def, mul_comm] using this
      let e1 : ℝ →L[ℝ] Mat 1 :=
        ({ toFun := fun r => Matrix.of ![![r]]
           map_add' := fun x y => by ext i j; fin_cases i; fin_cases j; simp
           map_smul' := fun c x => by ext i j; fin_cases i; fin_cases j; simp } :
          ℝ →ₗ[ℝ] Mat 1).toContinuousLinearMap
      have hd := e1.hasFDerivAt.comp_hasDerivAt t he
      have hmul : e1 (a * Real.exp (t * a)) = Matrix.of ![![a]] * Matrix.of ![![Real.exp (t * a)]] := by
        ext i j; fin_cases i; fin_cases j; simp [e1, Matrix.mul_apply]
      rw [hmul] at hd
      exact hd) 1
  simpa using h

private lemma norm_mat1 (a : ℝ) : ‖(Matrix.of ![![a]] : Mat 1)‖ = |a| := by
  rw [← norm_toCLM]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg a) fun x => ?_
    have hsq : ‖toCLM (Matrix.of ![![a]]) x‖ ^ 2 = (|a| * ‖x‖) ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, toCLM, Matrix.mulVec, dotProduct, Real.norm_eq_abs, mul_pow]
    exact le_of_eq (by
      nlinarith [norm_nonneg (toCLM (Matrix.of ![![a]]) x),
        mul_nonneg (abs_nonneg a) (norm_nonneg x)])
  · let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by simp [e₀, EuclideanSpace.norm_sq_eq]
      nlinarith [norm_nonneg e₀]
    have h := (toCLM (Matrix.of ![![a]])).le_opNorm e₀
    rw [he₀, mul_one] at h
    have hv : ‖toCLM (Matrix.of ![![a]]) e₀‖ = |a| := by
      have hsq : ‖toCLM (Matrix.of ![![a]]) e₀‖ ^ 2 = |a| ^ 2 := by
        simp [e₀, toCLM, EuclideanSpace.norm_sq_eq, dotProduct, Real.norm_eq_abs]
      nlinarith [norm_nonneg (toCLM (Matrix.of ![![a]]) e₀), abs_nonneg a]
    linarith

private lemma eigenvalues_mat1 (a : ℝ) : eigenvalues (Matrix.of ![![a]] : Mat 1) = {(a : ℂ)} := by
  ext z
  unfold eigenvalues
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly]
  simp [Matrix.det_unique, sub_eq_zero]

private lemma norm_entry_le_norm {n : ℕ} (A : Mat n) (i j : Fin n) : |A i j| ≤ ‖A‖ := by
  let e : State n := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have he : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j]
      · simp [e]
      · intro k _ hk; simp [e, Pi.single_eq_of_ne hk]
      · intro h; exact (h (Finset.mem_univ j)).elim
    nlinarith [norm_nonneg e]
  have happ : (toCLM A e).ofLp i = A i j := by
    change ∑ k : Fin n, A i k * (Pi.single j (1 : ℝ) : Fin n → ℝ) k = A i j
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact (h (Finset.mem_univ j)).elim
  calc |A i j| = ‖(toCLM A e).ofLp i‖ := by rw [happ, Real.norm_eq_abs]
    _ ≤ ‖toCLM A e‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖toCLM A‖ * ‖e‖ := (toCLM A).le_opNorm e
    _ = ‖A‖ := by rw [he, mul_one, norm_toCLM]

/-! ### Example 5.4: `bar K < tilde K` in dimension 3 -/

private def ex54_M : Mat 2 := Matrix.of ![![-1, 4], ![0, -1]]
private def ex54_Λ : Mat 3 := Matrix.of ![![-1, 4, 0], ![0, -1, 0], ![0, 0, -1]]
private def ex54_R : Mat 3 := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
private def ex54_mode : Mode 3 := (⟨2, by omega⟩, 1, ex54_Λ, ex54_R)
private def ex54_K : Set (Mode 3) := {ex54_mode}

private lemma ex54_D_eq : D ex54_mode = Matrix.of ![![-1]] := by
  ext i j
  rw [D, mul_fastRows_transpose_apply, fastRows_mul_apply]
  fin_cases i; fin_cases j
  simp [P, Λ, ell, ex54_mode, ex54_Λ]

private lemma ex54_A_eq : A ex54_mode = ex54_M := by
  ext i j
  rw [A, mul_slowRows_transpose_apply, slowRows_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [P, Λ, ell, ex54_mode, ex54_Λ, ex54_M]

private lemma ex54_B_eq : B ex54_mode = 0 := by
  ext i j
  rw [B, mul_fastRows_transpose_apply, slowRows_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [P, Λ, ell, ex54_mode, ex54_Λ]

private lemma ex54_C_eq : C ex54_mode = 0 := by
  ext i j
  rw [C, mul_slowRows_transpose_apply, fastRows_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [P, Λ, ell, ex54_mode, ex54_Λ]

private lemma ex54_M_eq : M ex54_mode = ex54_M := by
  rw [M, ex54_A_eq, ex54_B_eq, ex54_C_eq, Matrix.mul_zero]
  exact sub_zero ex54_M

private lemma ex54_F_eq : F ex54_mode = Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, -1]] := by
  ext i j
  rw [F, show P ex54_mode = 1 from rfl, inv_one, Matrix.one_mul, Matrix.mul_assoc,
    fastRows_transpose_mul_apply]
  simp only [fastRows_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Λ, ell, ex54_mode, ex54_Λ]

private lemma ex54_q_eq : q ex54_mode = Matrix.of ![![1, 0, 0], ![0, 1, 0]] := by
  ext i j
  rw [q, slowRows_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [P, ell, ex54_mode, Matrix.one_apply]

private lemma ex54_J_eq : J ex54_mode = Matrix.of ![![1, 0], ![0, 1], ![0, 0]] := by
  ext i j
  rw [J, ex54_C_eq, Matrix.mul_zero, sub_zero, show P ex54_mode = 1 from rfl, inv_one,
    Matrix.one_mul]
  fin_cases i <;> fin_cases j <;>
    simp [slowRows, ell, ex54_mode, Matrix.transpose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, Fin.ext_iff]

private lemma ex54_exp_M (s : ℝ) :
    exp (s • ex54_M) =
      Matrix.of ![![Real.exp (-s), 4 * s * Real.exp (-s)], ![0, Real.exp (-s)]] := by
  let Φ : ℝ → Mat 2 := fun t =>
    Matrix.of ![![Real.exp (-t), 4 * t * Real.exp (-t)], ![0, Real.exp (-t)]]
  let e1 : ℝ →L[ℝ] Mat 2 :=
    ({ toFun := fun r => Matrix.of ![![r, 0], ![0, r]]
       map_add' := fun x y => by ext i j; fin_cases i <;> fin_cases j <;> simp
       map_smul' := fun c x => by ext i j; fin_cases i <;> fin_cases j <;> simp } :
      ℝ →ₗ[ℝ] Mat 2).toContinuousLinearMap
  let e2 : ℝ →L[ℝ] Mat 2 :=
    ({ toFun := fun r => Matrix.of ![![0, r], ![0, 0]]
       map_add' := fun x y => by ext i j; fin_cases i <;> fin_cases j <;> simp
       map_smul' := fun c x => by ext i j; fin_cases i <;> fin_cases j <;> simp } :
      ℝ →ₗ[ℝ] Mat 2).toContinuousLinearMap
  have hΦ : ∀ t, Φ t = e1 (Real.exp (-t)) + e2 (4 * t * Real.exp (-t)) := fun t => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ, e1, e2]
  exact mat_exp_eq_of_ode ex54_M Φ
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Φ])
    (fun t => by
      have hd_e : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-t)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
      have hd_te : HasDerivAt (fun r : ℝ => 4 * r * Real.exp (-r))
          (4 * Real.exp (-t) - 4 * t * Real.exp (-t)) t := by
        have hlin : HasDerivAt (fun r : ℝ => 4 * r) 4 t := by
          simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
        convert hlin.mul hd_e using 1; ring
      have hd := (e1.hasFDerivAt.comp_hasDerivAt t hd_e).add (e2.hasFDerivAt.comp_hasDerivAt t hd_te)
      have hd' : HasDerivAt Φ (e1 (-Real.exp (-t)) + e2 (4 * Real.exp (-t) - 4 * t * Real.exp (-t))) t :=
        hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hΦ)
      have hmul : e1 (-Real.exp (-t)) + e2 (4 * Real.exp (-t) - 4 * t * Real.exp (-t)) =
          ex54_M * Φ t := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [e1, e2, ex54_M, Φ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [hmul] at hd'; exact hd') s

private lemma ex54_exp_F (s : ℝ) :
    exp (s • F ex54_mode) =
      Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, Real.exp (-s)]] := by
  let Φ : ℝ → Mat 3 := fun t =>
    Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, Real.exp (-t)]]
  let e : ℝ →L[ℝ] Mat 3 :=
    ({ toFun := fun r => Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, r]]
       map_add' := fun x y => by ext i j; fin_cases i <;> fin_cases j <;> simp
       map_smul' := fun c x => by ext i j; fin_cases i <;> fin_cases j <;> simp } :
      ℝ →ₗ[ℝ] Mat 3).toContinuousLinearMap
  let d0 : Mat 3 := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  have hΦ : Φ = fun t => d0 + e (Real.exp (-t)) := funext fun t => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ, d0, e]
  exact mat_exp_eq_of_ode (F ex54_mode) Φ
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Φ])
    (fun t => by
      have hd_e : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-t)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
      have hd := (hasDerivAt_const t d0).add (e.hasFDerivAt.comp_hasDerivAt t hd_e)
      rw [zero_add] at hd
      have hd' : HasDerivAt Φ (e (-Real.exp (-t))) t :=
        hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => congrFun hΦ r)
      have hmul : e (-Real.exp (-t)) = F ex54_mode * Φ t := by
        rw [ex54_F_eq]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [e, Φ, Matrix.mul_apply, Fin.sum_univ_three]
      rw [hmul] at hd'; exact hd') s

private lemma ex54_model : Model ex54_K := by
  refine ⟨by omega, ⟨ex54_mode, rfl⟩, isCompact_singleton, ?_⟩
  rintro _ rfl
  refine ⟨by simp [ell, ex54_mode], by simp [ell, ex54_mode], by simp [P, ex54_mode], ?_⟩
  intro z hz
  have hz' : z ∈ eigenvalues (Matrix.of ![![-1]] : Mat 1) := ex54_D_eq ▸ hz
  rw [eigenvalues_mat1, Set.mem_singleton_iff] at hz'
  rw [hz']; norm_num

private lemma ex54_bounded : Bounded (fastSet ex54_K) := by
  refine ⟨1, closure_minimal ?_ (isClosed_le continuous_norm continuous_const)⟩
  have hsub : Submonoid.closure {X : Mat 3 | ∃ i ∈ ex54_K, ∃ s : ℝ, 0 ≤ s ∧ X = U i s} ≤
      Submonoid.mk ⟨{X : Mat 3 | ‖X‖ ≤ 1}, fun {A B} hA hB => by
        change ‖A‖ ≤ 1 at hA; change ‖B‖ ≤ 1 at hB; change ‖A * B‖ ≤ 1
        exact (Matrix.l2_opNorm_mul A B).trans (by nlinarith [norm_nonneg A, norm_nonneg B])⟩
        (by change ‖(1 : Mat 3)‖ ≤ 1; simp) := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨i, hi, s, hs, rfl⟩
    rw [Set.mem_singleton_iff.mp hi]
    have hRn : ‖ex54_R‖ ≤ 1 := by
      rw [← norm_toCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_mul]
      have hsq : ‖toCLM ex54_R x‖ ^ 2 = ‖x‖ ^ 2 := by
        simp [toCLM, EuclideanSpace.norm_sq_eq, ex54_R, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Real.norm_eq_abs]; ring
      exact le_of_eq (by nlinarith [norm_nonneg (toCLM ex54_R x), norm_nonneg x])
    have hEn : ‖exp (s • F ex54_mode)‖ ≤ 1 := by
      rw [ex54_exp_F, ← norm_toCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_mul]
      have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hsq : ‖toCLM (Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, Real.exp (-s)]]) x‖ ^ 2 ≤
          ‖x‖ ^ 2 := by
        simp [toCLM, EuclideanSpace.norm_sq_eq, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Real.norm_eq_abs, mul_pow]
        have : Real.exp (-s) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-s)]
        nlinarith [sq_nonneg (x.ofLp 2)]
      exact le_of_sq_le_sq hsq (norm_nonneg x)
    change ‖ex54_R * exp (s • F ex54_mode)‖ ≤ 1
    exact (Matrix.l2_opNorm_mul _ _).trans
      (by nlinarith [norm_nonneg ex54_R, norm_nonneg (exp (s • F ex54_mode))])
  exact hsub

private def ex54_cast2 {i j : ex54_K} (X : Rect (ell j.val) (ell i.val)) : Mat 2 :=
  Matrix.of fun a b =>
    X (a.cast (by rw [Set.mem_singleton_iff.mp j.property]; rfl))
      (b.cast (by rw [Set.mem_singleton_iff.mp i.property]; rfl))

private lemma ex54_cast2_mul {i j k : ex54_K} (A : Rect (ell k.val) (ell j.val))
    (B : Rect (ell j.val) (ell i.val)) :
    ex54_cast2 (A * B) = ex54_cast2 A * ex54_cast2 B := by
  rcases i with ⟨_, hi⟩; rcases j with ⟨_, hj⟩; rcases k with ⟨_, hk⟩
  subst hi; subst hj; subst hk; rfl

theorem example_5_4 :
    ∃ (d : ℕ) (K : Set (Mode d)), Model K ∧ Bounded (fastSet K) ∧ bar K < tilde K := by
  refine ⟨3, ex54_K, ex54_model, ex54_bounded, ?_⟩
  have hE01 : q ex54_mode * ex54_R * J ex54_mode = Matrix.of ![![0, 1], ![0, 0]] := by
    rw [ex54_q_eq, ex54_J_eq]
    refine Matrix.ext fun i j => ?_
    change ((Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0]] : Matrix (Fin 2) (Fin 3) ℝ) *
      ex54_R * (Matrix.of ![![1, 0], ![0, 1], ![0, 0]] : Matrix (Fin 3) (Fin 2) ℝ)) i j =
      (Matrix.of ![![0, 1], ![0, 0]] : Mat 2) i j
    fin_cases i <;> fin_cases j <;>
      simp [ex54_R, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.mul_apply]
  have hE10 : q ex54_mode * ex54_R * ex54_R * J ex54_mode = Matrix.of ![![0, 0], ![1, 0]] := by
    rw [ex54_q_eq, ex54_J_eq]
    refine Matrix.ext fun i j => ?_
    change ((Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0]] : Matrix (Fin 2) (Fin 3) ℝ) *
      ex54_R * ex54_R * (Matrix.of ![![1, 0], ![0, 1], ![0, 0]] : Matrix (Fin 3) (Fin 2) ℝ)) i j =
      (Matrix.of ![![0, 0], ![1, 0]] : Mat 2) i j
    fin_cases i <;> fin_cases j <;>
      simp [ex54_R, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.mul_apply]
  -- Upper bound: `bar ex54_K ≤ -1`
  have hbar_le : bar ex54_K ≤ (-1 : EReal) := by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    cases c with
    | bot => exact absurd hc (by simp)
    | top => exact le_top
    | coe r =>
      have hr : -1 < r := EReal.coe_lt_coe_iff.mp hc
      let E01 : Mat 2 := Matrix.of ![![0, 1], ![0, 0]]
      have hkill : ∀ s : ℝ, E01 * exp (s • ex54_M) * E01 = 0 := fun s => by
        rw [ex54_exp_M]; ext i j; fin_cases i <;> fin_cases j <;> simp [E01, Matrix.mul_apply]
      have hred_form : ∀ {i j : ex54_K} {v : ℝ} {X : Rect (ell j.val) (ell i.val)},
          Reduced ex54_K {1} i j v X →
          (v = 0 ∧ ex54_cast2 X = 1) ∨ ex54_cast2 X = 0 ∨ ex54_cast2 X = E01 * exp (v • ex54_M) := by
        intro i j v X hred
        induction hred with
        | start =>
          rcases i with ⟨_, hi₀⟩; subst hi₀
          exact Or.inl ⟨rfl, by ext a b; rfl⟩
        | @mark j' t X' prev k s hs W hW ih =>
          have hW1 : W = 1 := Set.mem_singleton_iff.mp hW
          have hcast_eq : ex54_cast2 (q k.val * W * R j'.val * J j'.val * exp (s • M j'.val) * X') =
              E01 * exp (s • ex54_M) * ex54_cast2 X' := by
            rw [ex54_cast2_mul, ex54_cast2_mul]
            have h1 : ex54_cast2 (q k.val * W * R j'.val * J j'.val) = E01 := by
              rcases j' with ⟨_, hj'⟩; rcases k with ⟨_, hk⟩; subst hj'; subst hk
              rw [hW1, Matrix.mul_one]
              exact hE01
            have h2 : ex54_cast2 (exp (s • M j'.val)) = exp (s • ex54_M) := by
              rcases j' with ⟨_, hj'⟩; subst hj'; rw [ex54_M_eq]; rfl
            rw [h1, h2]
          rw [hcast_eq]
          rcases ih with ⟨rfl, h1⟩ | h0 | hE
          · right; right; rw [zero_add, h1, Matrix.mul_one]
          · right; left; rw [h0, Matrix.mul_zero]
          · right; left; rw [hE, ← Matrix.mul_assoc, hkill, Matrix.zero_mul]
      have hexp_M_bd : ∀ s : ℝ, 0 ≤ s → ‖exp (s • ex54_M)‖ ≤ (1 + 4 * s) * Real.exp (-s) := by
        intro s hs
        rw [ex54_exp_M, ← norm_toCLM]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
        have hsq : ‖toCLM (Matrix.of ![![Real.exp (-s), 4 * s * Real.exp (-s)], ![0, Real.exp (-s)]]) x‖ ^ 2 ≤
            ((1 + 4 * s) * Real.exp (-s) * ‖x‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
          have h0 : (toCLM (Matrix.of ![![Real.exp (-s), 4 * s * Real.exp (-s)], ![0, Real.exp (-s)]]) x).ofLp 0 =
              Real.exp (-s) * x.ofLp 0 + 4 * s * Real.exp (-s) * x.ofLp 1 := by
            simp [toCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          have h1 : (toCLM (Matrix.of ![![Real.exp (-s), 4 * s * Real.exp (-s)], ![0, Real.exp (-s)]]) x).ofLp 1 =
              Real.exp (-s) * x.ofLp 1 := by
            simp [toCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          rw [h0, h1]
          have hcs : (x.ofLp 0 + 4 * s * x.ofLp 1) ^ 2 ≤
              (1 + 4 * s) * (x.ofLp 0 ^ 2 + 4 * s * x.ofLp 1 ^ 2) := by
            nlinarith [sq_nonneg (x.ofLp 0 - x.ofLp 1), show 0 ≤ 4 * s by linarith]
          have hsub : (Real.exp (-s) * x.ofLp 0 + 4 * s * Real.exp (-s) * x.ofLp 1) ^ 2 +
              (Real.exp (-s) * x.ofLp 1) ^ 2 =
              Real.exp (-s) ^ 2 * ((x.ofLp 0 + 4 * s * x.ofLp 1) ^ 2 + x.ofLp 1 ^ 2) := by ring
          rw [hsub]
          have : (x.ofLp 0 + 4 * s * x.ofLp 1) ^ 2 + x.ofLp 1 ^ 2 ≤
              (1 + 4 * s) ^ 2 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
            have hnn : 0 ≤ 16 * s ^ 2 * x.ofLp 0 ^ 2 + 4 * s * x.ofLp 0 ^ 2 +
                4 * s * x.ofLp 1 ^ 2 + 4 * s * (x.ofLp 0 - x.ofLp 1) ^ 2 := by positivity
            linarith
          rw [mul_pow]
          exact (mul_le_mul_of_nonneg_left this (sq_nonneg (Real.exp (-s)))).trans_eq (by ring)
        exact le_of_sq_le_sq hsq (by positivity)
      have hE01_n : ‖E01‖ ≤ 1 := by
        rw [← norm_toCLM]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
        rw [one_mul]
        have hsq : ‖toCLM E01 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          simp [toCLM, E01, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
            Real.norm_eq_abs]; exact sq_nonneg _
        exact le_of_sq_le_sq hsq (norm_nonneg x)
      let δ : ℝ := (r + 1) / 2
      have hδ : 0 < δ := show 0 < (r + 1) / 2 by linarith
      have hlin_le : ∀ t : ℝ, 0 ≤ t → 1 + 4 * t ≤ (1 + 4 / δ) * Real.exp (δ * t) := fun t ht => by
        have h1 : 1 ≤ Real.exp (δ * t) := Real.one_le_exp (by positivity)
        have h2 : δ * t ≤ Real.exp (δ * t) := by linarith [Real.add_one_le_exp (δ * t)]
        have h3 : 4 * t = (4 / δ) * (δ * t) := by field_simp [hδ.ne']
        nlinarith [h1, h2, h3, div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hδ.le]
      refine growth_le_of_exp_bound (C := (1 + 4 / δ) ^ 2) (T := 1) (by positivity) fun t ht => ?_
      refine iSup_le fun i => iSup_le fun j => iSup_le fun X => iSup_le fun v =>
        iSup_le fun hred => iSup_le fun hvt => ENNReal.ofReal_le_ofReal ?_
      have hv0 : 0 ≤ v := by
        clear hvt; induction hred with
        | start => exact le_rfl
        | mark _ _ s hs _ _ ih => linarith
      have hform := hred_form hred
      have hnorm_eq : ‖exp ((t - v) • M j.val) * X‖ = ‖exp ((t - v) • ex54_M) * ex54_cast2 X‖ := by
        rcases i with ⟨_, hi⟩; rcases j with ⟨_, hj⟩; subst hi; subst hj; rw [ex54_M_eq]; rfl
      rw [hnorm_eq]
      have h1 : ‖exp ((t - v) • ex54_M)‖ ≤ (1 + 4 * t) * Real.exp (-(t - v)) :=
        (hexp_M_bd (t - v) (sub_nonneg.mpr hvt)).trans (by gcongr; linarith)
      have hlin := hlin_le t (by linarith)
      have hC1 : 1 ≤ 1 + 4 / δ := by linarith [show 0 ≤ 4 / δ by positivity]
      have hE1 : 1 ≤ Real.exp (δ * t) := Real.one_le_exp (by positivity)
      rcases hform with ⟨rfl, hX1⟩ | hX0 | hXE
      · rw [hX1, Matrix.mul_one]
        calc ‖exp ((t - 0) • ex54_M)‖ ≤ (1 + 4 * t) * Real.exp (-(t - 0)) := h1
          _ ≤ ((1 + 4 / δ) * Real.exp (δ * t)) * Real.exp (-t) := by
              rw [sub_zero]; exact mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
          _ ≤ ((1 + 4 / δ) * Real.exp (δ * t)) ^ 2 * Real.exp (-t) := by
              have hge1 : 1 ≤ (1 + 4 / δ) * Real.exp (δ * t) := one_le_mul_of_one_le_of_one_le hC1 hE1
              exact mul_le_mul_of_nonneg_right (by nlinarith only [hge1]) (Real.exp_pos _).le
          _ = (1 + 4 / δ) ^ 2 * Real.exp (r * t) := by
              rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
              congr 2; simp only [δ]; push_cast; ring
      · rw [hX0, Matrix.mul_zero, norm_zero]; positivity
      · have h2 : ‖ex54_cast2 X‖ ≤ (1 + 4 * t) * Real.exp (-v) := by
          rw [hXE]
          calc ‖E01 * exp (v • ex54_M)‖ ≤ ‖E01‖ * ‖exp (v • ex54_M)‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ 1 * ((1 + 4 * v) * Real.exp (-v)) := by gcongr; exact hexp_M_bd v hv0
            _ ≤ (1 + 4 * t) * Real.exp (-v) := by rw [one_mul]; gcongr
        calc ‖exp ((t - v) • ex54_M) * ex54_cast2 X‖
            ≤ ‖exp ((t - v) • ex54_M)‖ * ‖ex54_cast2 X‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ ((1 + 4 * t) * Real.exp (-(t - v))) * ((1 + 4 * t) * Real.exp (-v)) := by gcongr
          _ = (1 + 4 * t) ^ 2 * Real.exp (-t) := by
              rw [show (1 + 4 * t) * Real.exp (-(t - v)) * ((1 + 4 * t) * Real.exp (-v)) =
                  (1 + 4 * t) ^ 2 * (Real.exp (-(t - v)) * Real.exp (-v)) by ring, ← Real.exp_add]
              congr 2; ring
          _ ≤ ((1 + 4 / δ) * Real.exp (δ * t)) ^ 2 * Real.exp (-t) := by gcongr
          _ = (1 + 4 / δ) ^ 2 * Real.exp (r * t) := by
              rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
              congr 2; simp only [δ]; push_cast; ring
  -- Lower bound: `0 ≤ tilde ex54_K`
  have htilde_ge : (0 : EReal) ≤ tilde ex54_K := by
    let im : ex54_K := ⟨ex54_mode, rfl⟩
    have hR_mem : ex54_R ∈ fastSet ex54_K := subset_closure (Submonoid.subset_closure
      ⟨ex54_mode, rfl, 0, le_rfl, by simp [U, ex54_mode]⟩)
    have hpow : ∀ m : ℕ, 1 ≤ m → ∃ X : Rect (ell im.val) (ell im.val),
        Reduced ex54_K (fastSet ex54_K) im im (m : ℝ) X ∧
        ex54_cast2 X 0 1 = 0 ∧ ex54_cast2 X 1 1 = (4 * Real.exp (-1)) ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        let step1 : Rect (ell im.val) (ell im.val) :=
          q im.val * ex54_R * R im.val * J im.val * exp ((1 : ℝ) • M im.val) * 1
        refine ⟨step1, ?_, ?_⟩
        · have hmark := Reduced.mark (Reduced.start (i := im)) im 1 zero_lt_one ex54_R hR_mem
          simpa [step1] using hmark
        · have heq : ex54_cast2 (i := im) (j := im) step1 =
              ex54_cast2 (i := im) (j := im) (q im.val * ex54_R * R im.val * J im.val) *
              exp ((1 : ℝ) • ex54_M) := by
            have h1 : step1 = (q im.val * ex54_R * R im.val * J im.val) * exp ((1 : ℝ) • M im.val) :=
              Matrix.mul_one _
            rw [h1, ex54_cast2_mul]
            refine congrArg₂ (· * ·) rfl ?_
            change exp ((1 : ℝ) • M ex54_mode) = exp ((1 : ℝ) • ex54_M)
            rw [ex54_M_eq]; congr 1
          have hE10c : ex54_cast2 (i := im) (j := im) (q im.val * ex54_R * R im.val * J im.val) =
              Matrix.of ![![0, 0], ![1, 0]] := by
            ext a b; change (q ex54_mode * ex54_R * ex54_R * J ex54_mode) a b = _
            rw [hE10]
          rw [heq, hE10c, ex54_exp_M]
          constructor <;> simp [Matrix.mul_apply]
      | succ m hm ih =>
        obtain ⟨X, hred, h01, hent⟩ := ih
        let step : Rect (ell im.val) (ell im.val) :=
          q im.val * ex54_R * R im.val * J im.val * exp ((1 : ℝ) • M im.val) * X
        refine ⟨step, ?_, ?_⟩
        · have hmark := Reduced.mark hred im 1 zero_lt_one ex54_R hR_mem
          simpa [step, Nat.cast_add, Nat.cast_one] using hmark
        · have heq : ex54_cast2 (i := im) (j := im) step =
              ex54_cast2 (i := im) (j := im) (q im.val * ex54_R * R im.val * J im.val) *
              exp ((1 : ℝ) • ex54_M) * ex54_cast2 (i := im) (j := im) X := by
            rw [show step = (q im.val * ex54_R * R im.val * J im.val) * exp ((1 : ℝ) • M im.val) * X from rfl,
              ex54_cast2_mul, ex54_cast2_mul]
            refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) rfl
            change exp ((1 : ℝ) • M ex54_mode) = exp ((1 : ℝ) • ex54_M)
            rw [ex54_M_eq]; congr 1
          have hE10c : ex54_cast2 (i := im) (j := im) (q im.val * ex54_R * R im.val * J im.val) =
              Matrix.of ![![0, 0], ![1, 0]] := by
            ext a b; change (q ex54_mode * ex54_R * ex54_R * J ex54_mode) a b = _
            rw [hE10]
          rw [heq, hE10c, ex54_exp_M]
          constructor
          · simp [Matrix.mul_apply]
          · simp [Matrix.mul_apply, h01, hent, pow_succ]; ring
    have h4e : 1 ≤ 4 * Real.exp (-1) := by
      rw [Real.exp_neg]
      have : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      exact (le_mul_inv_iff₀ (Real.exp_pos 1)).mpr (by linarith)
    refine le_growth_of_exp_bound (C := Real.exp (-1)) (T := 1) (Real.exp_pos _) fun t ht => ?_
    let m : ℕ := Nat.floor t
    have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast ht)
    have hmt : (m : ℝ) ≤ t := Nat.floor_le (by linarith)
    have hm_gt : t - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one t]
    obtain ⟨X, hred, _, hent⟩ := hpow m hm1
    have hobs : ENNReal.ofReal ‖exp ((t - m) • M ex54_mode) * X‖ ≤
        slowWorst ex54_K (fastSet ex54_K) t :=
      le_iSup_of_le im (le_iSup_of_le im (le_iSup_of_le X
        (le_iSup_of_le (m : ℝ) (le_iSup_of_le hred (le_iSup_of_le hmt le_rfl)))))
    refine le_trans ?_ hobs
    refine ENNReal.ofReal_le_ofReal ?_
    have hge_entry : Real.exp (-1) ≤ ‖exp ((t - m) • M ex54_mode) * X‖ := by
      have hnorm : ‖exp ((t - m) • M ex54_mode) * X‖ = ‖exp ((t - m) • ex54_M) * ex54_cast2 X‖ := by
        show ‖exp ((t - m) • M im.val) * X‖ = _
        rw [show M im.val = ex54_M from ex54_M_eq]; rfl
      rw [hnorm]
      have h1 := norm_entry_le_norm (exp ((t - m) • ex54_M) * ex54_cast2 X) 1 1
      have h11' : (exp ((t - m) • ex54_M) * ex54_cast2 X) 1 1 =
          Real.exp (-(t - m)) * (4 * Real.exp (-1)) ^ m := by
        rw [ex54_exp_M]; simp [Matrix.mul_apply, hent]
      rw [h11', abs_of_nonneg (by positivity)] at h1
      have hpow1 : 1 ≤ (4 * Real.exp (-1)) ^ m := one_le_pow₀ h4e
      have hexp1 : Real.exp (-1) ≤ Real.exp (-(t - m)) := Real.exp_le_exp.mpr (by linarith)
      exact (le_of_eq (mul_one (Real.exp (-1))).symm).trans
        ((mul_le_mul hexp1 hpow1 zero_le_one (Real.exp_pos _).le).trans h1)
    simpa [zero_mul] using hge_entry
  exact lt_of_le_of_lt hbar_le (lt_of_lt_of_le (by norm_num : (-1 : EReal) < 0) htilde_ge)

/-! ### Example 5.2: `tilde K < l` in dimension 2 -/

private def ex52_Λ (σ : ℝ) : Mat 2 := Matrix.of ![![1 / 2, -σ], ![σ, -1]]
private def ex52_mode (σ : ℝ) : Mode 2 := (⟨1, by omega⟩, 1, ex52_Λ σ, 1)
private def ex52_K : Set (Mode 2) := {ex52_mode 1, ex52_mode (-1)}

private lemma ex52_D_eq (σ : ℝ) : D (ex52_mode σ) = Matrix.of ![![-1]] := by
  ext i j
  rw [D, mul_fastRows_transpose_apply, fastRows_mul_apply]
  fin_cases i; fin_cases j
  simp [P, Λ, ell, ex52_mode, ex52_Λ]

private lemma ex52_A_eq (σ : ℝ) : A (ex52_mode σ) = Matrix.of ![![1 / 2]] := by
  ext i j
  rw [A, mul_slowRows_transpose_apply, slowRows_mul_apply]
  fin_cases i; fin_cases j
  simp [P, Λ, ell, ex52_mode, ex52_Λ]

private lemma ex52_B_eq (σ : ℝ) : B (ex52_mode σ) = Matrix.of ![![-σ]] := by
  ext i j
  rw [B, mul_fastRows_transpose_apply, slowRows_mul_apply]
  fin_cases i; fin_cases j
  simp [P, Λ, ell, ex52_mode, ex52_Λ]

private lemma ex52_C_eq (σ : ℝ) : C (ex52_mode σ) = Matrix.of ![![σ]] := by
  ext i j
  rw [C, mul_slowRows_transpose_apply, fastRows_mul_apply]
  fin_cases i; fin_cases j
  simp [P, Λ, ell, ex52_mode, ex52_Λ]

private lemma ex52_D_inv (σ : ℝ) : (D (ex52_mode σ))⁻¹ = Matrix.of ![![-1]] := by
  rw [ex52_D_eq]
  refine Matrix.inv_eq_right_inv ?_
  have h : (Matrix.of ![![(-1 : ℝ)]] * Matrix.of ![![-1]] : Mat 1) = 1 := by
    ext a b; fin_cases a; fin_cases b; rw [Matrix.mul_apply, Fin.sum_univ_one]; norm_num
  exact h

private lemma ex52_M_eq (σ : ℝ) (hσ : σ ^ 2 = 1) : M (ex52_mode σ) = Matrix.of ![![-1 / 2]] := by
  rw [M, ex52_A_eq, ex52_B_eq, ex52_C_eq, ex52_D_inv]
  have h : (Matrix.of ![![(1 / 2 : ℝ)]] - Matrix.of ![![-σ]] * Matrix.of ![![-1]] *
      Matrix.of ![![σ]] : Mat 1) = Matrix.of ![![-1 / 2]] := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.head_cons, Fin.isValue]
    change (1 / 2 : ℝ) - (-σ) * (-1) * σ = -1 / 2
    nlinarith only [hσ]
  exact h

private lemma ex52_q_eq (σ : ℝ) : q (ex52_mode σ) = Matrix.of ![![1, 0]] := by
  ext i j
  rw [q, slowRows_mul_apply]
  fin_cases i; fin_cases j <;>
    simp [P, ell, ex52_mode, Matrix.one_apply]

private lemma ex52_J_eq (σ : ℝ) : J (ex52_mode σ) = Matrix.of ![![1], ![σ]] := by
  ext i j
  rw [J, show P (ex52_mode σ) = 1 from rfl, inv_one, Matrix.one_mul, ex52_D_inv, ex52_C_eq]
  rw [Matrix.sub_apply]
  let FT : Matrix (Fin 2) (Fin 1) ℝ := (fastRows (ex52_mode σ)).transpose
  have hprod : (Matrix.of ![![(-1 : ℝ)]] * Matrix.of ![![σ]] : Mat 1) = Matrix.of ![![-σ]] := by
    ext a b; fin_cases a; fin_cases b; rw [Matrix.mul_apply, Fin.sum_univ_one]; simp
  have hassoc : (FT * (Matrix.of ![![(-1 : ℝ)]] : Mat 1) * (Matrix.of ![![σ]] : Mat 1)) i j =
      (FT * ((Matrix.of ![![(-1 : ℝ)]] : Mat 1) * (Matrix.of ![![σ]] : Mat 1))) i j :=
    congrFun (congrFun (Matrix.mul_assoc FT _ _) i) j
  change (slowRows (ex52_mode σ)).transpose i j -
      (FT * (Matrix.of ![![(-1 : ℝ)]] : Mat 1) * (Matrix.of ![![σ]] : Mat 1)) i j = _
  rw [hassoc, hprod]
  fin_cases i <;> fin_cases j <;>
    simp [FT, slowRows, fastRows, ell, ex52_mode, Matrix.transpose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.isValue]

private lemma ex52_F_eq (σ : ℝ) : F (ex52_mode σ) = Matrix.of ![![0, 0], ![σ, -1]] := by
  ext i j
  rw [F, show P (ex52_mode σ) = 1 from rfl, inv_one, Matrix.one_mul, Matrix.mul_assoc,
    fastRows_transpose_mul_apply]
  simp only [fastRows_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Λ, ell, ex52_mode, ex52_Λ]

private lemma ex52_exp_F (σ s : ℝ) :
    exp (s • F (ex52_mode σ)) =
      Matrix.of ![![1, 0], ![σ * (1 - Real.exp (-s)), Real.exp (-s)]] := by
  let Φ : ℝ → Mat 2 := fun t =>
    Matrix.of ![![1, 0], ![σ * (1 - Real.exp (-t)), Real.exp (-t)]]
  let e : ℝ →L[ℝ] Mat 2 :=
    ({ toFun := fun r => Matrix.of ![![0, 0], ![-σ * r, r]]
       map_add' := fun x y => by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
       map_smul' := fun c x => by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring } :
      ℝ →ₗ[ℝ] Mat 2).toContinuousLinearMap
  let d0 : Mat 2 := Matrix.of ![![1, 0], ![σ, 0]]
  have hΦ : Φ = fun t => d0 + e (Real.exp (-t)) := funext fun t => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ, d0, e] <;> ring
  exact mat_exp_eq_of_ode (F (ex52_mode σ)) Φ
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Φ])
    (fun t => by
      have hd_e : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-t)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
      have hd := (hasDerivAt_const t d0).add (e.hasFDerivAt.comp_hasDerivAt t hd_e)
      rw [zero_add] at hd
      have hd' : HasDerivAt Φ (e (-Real.exp (-t))) t :=
        hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => congrFun hΦ r)
      have hmul : e (-Real.exp (-t)) = F (ex52_mode σ) * Φ t := by
        rw [ex52_F_eq]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [e, Φ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [hmul] at hd'; exact hd') s

private lemma ex52_model : Model ex52_K := by
  refine ⟨by omega, ⟨ex52_mode 1, Or.inl rfl⟩,
    ((Set.finite_singleton (ex52_mode (-1))).insert (ex52_mode 1)).isCompact, ?_⟩
  rintro i (rfl | rfl) <;>
    exact ⟨by simp [ell, ex52_mode], by simp [ell, ex52_mode], by simp [P, ex52_mode], fun z hz => by
      have hz' : z ∈ eigenvalues (Matrix.of ![![-1]] : Mat 1) := ex52_D_eq _ ▸ hz
      rw [eigenvalues_mat1, Set.mem_singleton_iff] at hz'
      rw [hz']; norm_num⟩

private def ex52_box : Set (Mat 2) :=
  {W | W 0 0 = 1 ∧ W 0 1 = 0 ∧ 0 ≤ W 1 1 ∧ |W 1 0| + W 1 1 ≤ 1}

private lemma ex52_fastSet_sub : fastSet ex52_K ⊆ ex52_box := by
  have hclosed : IsClosed ex52_box := by
    have hev : ∀ i j : Fin 2, Continuous (fun W : Mat 2 => W i j) := fun i j =>
      (continuous_apply j).comp (continuous_apply i)
    have h1 : IsClosed {W : Mat 2 | W 0 0 = 1} := isClosed_eq (hev 0 0) continuous_const
    have h2 : IsClosed {W : Mat 2 | W 0 1 = 0} := isClosed_eq (hev 0 1) continuous_const
    have h3 : IsClosed {W : Mat 2 | 0 ≤ W 1 1} := isClosed_le continuous_const (hev 1 1)
    have h4 : IsClosed {W : Mat 2 | |W 1 0| + W 1 1 ≤ 1} :=
      isClosed_le ((continuous_abs.comp (hev 1 0)).add (hev 1 1)) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hsub : Submonoid.closure {X : Mat 2 | ∃ i ∈ ex52_K, ∃ s : ℝ, 0 ≤ s ∧ X = U i s} ≤
      Submonoid.mk ⟨ex52_box, fun {A B} hA hB => by
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2.1, hB.1]
        · simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2.1, hB.2.1]
        · simp [Matrix.mul_apply, Fin.sum_univ_two, hB.2.1]; exact mul_nonneg hA.2.2.1 hB.2.2.1
        · simp only [Matrix.mul_apply, Fin.sum_univ_two, hB.1, hB.2.1, mul_one, mul_zero, zero_add]
          have htri := abs_add_le (A 1 0) (A 1 1 * B 1 0)
          rw [abs_mul, abs_of_nonneg hA.2.2.1] at htri
          nlinarith [hA.2.2.1, hA.2.2.2, hB.2.2.2]⟩
      ⟨rfl, rfl, zero_le_one, by norm_num⟩ := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨i, (rfl | rfl), s, hs, rfl⟩
    · show U (ex52_mode 1) s ∈ ex52_box
      rw [show U (ex52_mode 1) s = exp (s • F (ex52_mode 1)) by simp [U, R, ex52_mode], ex52_exp_F]
      refine ⟨by simp, by simp, by simp [(Real.exp_pos (-s)).le], ?_⟩
      have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      simp [abs_of_nonneg (by linarith : 0 ≤ 1 - Real.exp (-s))]
    · show U (ex52_mode (-1)) s ∈ ex52_box
      rw [show U (ex52_mode (-1)) s = exp (s • F (ex52_mode (-1))) by simp [U, R, ex52_mode],
        ex52_exp_F]
      refine ⟨by simp, by simp, by simp [(Real.exp_pos (-s)).le], ?_⟩
      have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show |-1 * (1 - Real.exp (-s))| = 1 - Real.exp (-s) by
        rw [neg_one_mul, abs_neg, abs_of_nonneg (by linarith)]]
      linarith
  exact closure_minimal hsub hclosed

private lemma ex52_bounded : Bounded (fastSet ex52_K) := by
  refine ⟨2, fun W hW => ?_⟩
  have h := ex52_fastSet_sub hW
  rw [← norm_toCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  have h1 : (toCLM W x).ofLp 0 = x.ofLp 0 := by
    simp [toCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h.1, h.2.1]
  have h2 : (toCLM W x).ofLp 1 = W 1 0 * x.ofLp 0 + W 1 1 * x.ofLp 1 := by
    simp [toCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsq : ‖toCLM W x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, h1, h2, mul_pow]
    have ha : |W 1 0| ≤ 1 := by linarith [h.2.2.1, h.2.2.2]
    have hb : W 1 1 ≤ 1 := by linarith [abs_nonneg (W 1 0), h.2.2.2]
    have hc : (W 1 0 * x.ofLp 0 + W 1 1 * x.ofLp 1) ^ 2 ≤
        2 * (W 1 0 * x.ofLp 0) ^ 2 + 2 * (W 1 1 * x.ofLp 1) ^ 2 := by
      nlinarith [sq_nonneg (W 1 0 * x.ofLp 0 - W 1 1 * x.ofLp 1)]
    have hw0 : W 1 0 ^ 2 ≤ 1 := by nlinarith [sq_abs (W 1 0), abs_nonneg (W 1 0)]
    have hw1 : W 1 1 ^ 2 ≤ 1 := by nlinarith [h.2.2.1]
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma ex52_ell (k : ex52_K) : ell k.val = 1 := by
  rcases k.property with h | h <;> rw [h] <;> rfl

private def ex52_cast1 {i j : ex52_K} (X : Rect (ell j.val) (ell i.val)) : Mat 1 :=
  Matrix.of fun a b =>
    X (a.cast (ex52_ell j).symm) (b.cast (ex52_ell i).symm)

theorem example_5_2 :
    ∃ (d : ℕ) (K : Set (Mode d)) (l : ℝ), Model K ∧ Bounded (fastSet K) ∧
      Tendsto (exponent K) (𝓝[>] 0) (𝓝 (l : EReal)) ∧ tilde K < (l : EReal) := by
  obtain ⟨l, hl_tend, _, _, _, _⟩ := (theorem_1_3_partA ex52_K ex52_model).1 ex52_bounded
  refine ⟨2, ex52_K, l, ex52_model, ex52_bounded, hl_tend, ?_⟩
  -- 1. `tilde ex52_K ≤ -1/2`
  have htilde_le : tilde ex52_K ≤ (-1 / 2 : EReal) := by
    have hjump_entry : ∀ (σ : ℝ) (W : Mat 2), W 0 0 = 1 → W 0 1 = 0 →
        ((Matrix.of ![![(1 : ℝ), 0]] * W * (1 : Mat 2) * Matrix.of ![![1], ![σ]]) : Mat 1) 0 0 = 1 := by
      intro σ W h00 h01
      rw [Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two]
      simp [h00, h01]
    have hjump : ∀ (j k : ex52_K) (W : Mat 2), W ∈ fastSet ex52_K →
        ex52_cast1 (q k.val * W * R j.val * J j.val) = 1 := by
      rintro ⟨j, hj⟩ ⟨k, hk⟩ W hW
      have hb := ex52_fastSet_sub hW
      have hj' : j = ex52_mode 1 ∨ j = ex52_mode (-1) := hj
      have hk' : k = ex52_mode 1 ∨ k = ex52_mode (-1) := hk
      ext a b; fin_cases a; fin_cases b
      rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl
      · change (q (ex52_mode 1) * W * R (ex52_mode 1) * J (ex52_mode 1))
          ⟨0, by simp [ell, ex52_mode]⟩ ⟨0, by simp [ell, ex52_mode]⟩ = 1
        rw [ex52_q_eq, ex52_J_eq]; exact hjump_entry 1 W hb.1 hb.2.1
      · change (q (ex52_mode (-1)) * W * R (ex52_mode 1) * J (ex52_mode 1))
          ⟨0, by simp [ell, ex52_mode]⟩ ⟨0, by simp [ell, ex52_mode]⟩ = 1
        rw [ex52_q_eq, ex52_J_eq]; exact hjump_entry 1 W hb.1 hb.2.1
      · change (q (ex52_mode 1) * W * R (ex52_mode (-1)) * J (ex52_mode (-1)))
          ⟨0, by simp [ell, ex52_mode]⟩ ⟨0, by simp [ell, ex52_mode]⟩ = 1
        rw [ex52_q_eq, ex52_J_eq]; exact hjump_entry (-1) W hb.1 hb.2.1
      · change (q (ex52_mode (-1)) * W * R (ex52_mode (-1)) * J (ex52_mode (-1)))
          ⟨0, by simp [ell, ex52_mode]⟩ ⟨0, by simp [ell, ex52_mode]⟩ = 1
        rw [ex52_q_eq, ex52_J_eq]; exact hjump_entry (-1) W hb.1 hb.2.1
    have hred_eq : ∀ {i j : ex52_K} {v : ℝ} {X : Rect (ell j.val) (ell i.val)},
        Reduced ex52_K (fastSet ex52_K) i j v X →
        ex52_cast1 X = Matrix.of ![![Real.exp (-v / 2)]] := by
      intro i j v X hred
      induction hred with
      | start =>
        rcases i with ⟨_, hi₀ | hi₀⟩ <;> subst hi₀ <;>
          (ext a b; fin_cases a; fin_cases b; simp [ex52_cast1])
      | @mark j t X prev k s hs W hW ih =>
        have hMexp_mat1 : ∀ (Y : Mat 1), Y = Matrix.of ![![(-1 / 2 : ℝ)]] →
            exp (s • Y) = (Matrix.of ![![Real.exp (-s / 2)]] : Mat 1) := by
          rintro _ rfl
          rw [show s • (Matrix.of ![![(-1 / 2 : ℝ)]] : Mat 1) = Matrix.of ![![-s / 2]] by
            ext a b; fin_cases a; fin_cases b; simp; ring, mat1_exp]
        have hMexp : ∀ (σ : ℝ), σ ^ 2 = 1 →
            (exp (s • M (ex52_mode σ)) : Mat 1) = Matrix.of ![![Real.exp (-s / 2)]] := by
          intro σ hσ
          have hm : (M (ex52_mode σ) : Mat 1) = Matrix.of ![![(-1 / 2 : ℝ)]] := by
            ext a b; fin_cases a; fin_cases b
            have := congrFun (congrFun (ex52_M_eq σ hσ) ⟨0, by simp [ell, ex52_mode]⟩)
              ⟨0, by simp [ell, ex52_mode]⟩
            simpa [Matrix.of_apply] using this
          exact hMexp_mat1 _ hm
        have hstep : ex52_cast1 (q k.val * W * R j.val * J j.val * exp (s • M j.val) * X) =
            ex52_cast1 (q k.val * W * R j.val * J j.val) *
              Matrix.of ![![Real.exp (-s / 2)]] * ex52_cast1 X := by
          rcases i with ⟨_, hi | hi⟩ <;> rcases j with ⟨_, hj | hj⟩ <;>
            rcases k with ⟨_, hk | hk⟩ <;> subst hi <;> subst hj <;> subst hk
          · change _ = _ * Matrix.of ![![Real.exp (-s / 2)]] * _; rw [← hMexp 1 (by norm_num)]; rfl
          · change _ = _ * Matrix.of ![![Real.exp (-s / 2)]] * _; rw [← hMexp 1 (by norm_num)]; rfl
          · change _ = _ * Matrix.of ![![Real.exp (-s / 2)]] * _; rw [← hMexp (-1) (by norm_num)]; rfl
          · change _ = _ * Matrix.of ![![Real.exp (-s / 2)]] * _; rw [← hMexp (-1) (by norm_num)]; rfl
          · change _ = _ * Matrix.of ![![Real.exp (-s / 2)]] * _; rw [← hMexp 1 (by norm_num)]; rfl
          · change _ = _ * Matrix.of ![![Real.exp (-s / 2)]] * _; rw [← hMexp 1 (by norm_num)]; rfl
          · change _ = _ * Matrix.of ![![Real.exp (-s / 2)]] * _; rw [← hMexp (-1) (by norm_num)]; rfl
          · change _ = _ * Matrix.of ![![Real.exp (-s / 2)]] * _; rw [← hMexp (-1) (by norm_num)]; rfl
        rw [hstep, hjump j k W hW, Matrix.one_mul, ih]
        ext a b; fin_cases a; fin_cases b
        simp [Matrix.mul_apply, ← Real.exp_add]; congr 1; ring
    refine growth_le_of_exp_bound (C := 1) (T := 1) zero_lt_one fun t _ => ?_
    refine iSup_le fun i => iSup_le fun j => iSup_le fun X => iSup_le fun v =>
      iSup_le fun hred => iSup_le fun _ => ENNReal.ofReal_le_ofReal ?_
    have hX := hred_eq hred
    have hnorm_eq : ‖exp ((t - v) • M j.val) * X‖ =
        ‖exp ((t - v) • (Matrix.of ![![-1 / 2]] : Mat 1)) * ex52_cast1 X‖ := by
      rcases i with ⟨i', hi'⟩; rcases j with ⟨j', hj'⟩
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
        (rw [ex52_M_eq _ (by norm_num)]; rfl)
    rw [hnorm_eq, hX,
      show (t - v) • (Matrix.of ![![-1 / 2]] : Mat 1) = Matrix.of ![![-(t - v) / 2]] by
        ext a b; fin_cases a; fin_cases b; simp; ring,
      mat1_exp]
    have hprod : (Matrix.of ![![Real.exp (-(t - v) / 2)]] *
        Matrix.of ![![Real.exp (-v / 2)]] : Mat 1) = Matrix.of ![![Real.exp (-t / 2)]] := by
      ext a b; fin_cases a; fin_cases b
      simp [Matrix.mul_apply, ← Real.exp_add]; congr 1; ring
    rw [hprod, norm_mat1, abs_of_pos (Real.exp_pos _), one_mul]
    exact le_of_eq (congrArg Real.exp (by ring))
  -- 2. `0 ≤ exponent ex52_K ε` for every `ε > 0` via alternating word `w(s)`
  have hnonneg : ∀ ε : ℝ, 0 < ε → (0 : EReal) ≤ exponent ex52_K ε := by
    intro ε hε
    let Hpos := physical ε (ex52_mode 1)
    let Hneg := physical ε (ex52_mode (-1))
    let Y : ℝ → Mat 2 := fun s => exp (s • Hneg) * exp (s • Hpos)
    have hH_sum : Hneg + Hpos = Matrix.of ![![1, 0], ![0, -2 / ε]] := by
      have hG : ∀ σ : ℝ, G (ex52_mode σ) = Matrix.of ![![1 / 2, -σ], ![0, 0]] := fun σ => by
        ext i j
        rw [G, show P (ex52_mode σ) = 1 from rfl, inv_one, Matrix.one_mul, Matrix.mul_assoc,
          slowRows_transpose_mul_apply]
        simp only [slowRows_mul_apply]
        fin_cases i <;> fin_cases j <;>
          simp [Λ, ell, ex52_mode, ex52_Λ]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Hpos, Hneg, physical, ex52_F_eq, hG] <;> ring
    have hY_0 : Y 0 = 1 := by simp [Y]
    have hY_d : HasDerivAt Y (Hneg + Hpos) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => exp (s • Hneg)) Hneg 0 := by
        simpa [mat_exp_zero] using hasDerivAt_exp_smul_right Hneg 0
      have h2 : HasDerivAt (fun s : ℝ => exp (s • Hpos)) Hpos 0 := by
        simpa [mat_exp_zero] using hasDerivAt_exp_smul_right Hpos 0
      have hm := h1.mul h2
      have heq_f : ((fun s : ℝ => exp (s • Hneg)) * (fun s : ℝ => exp (s • Hpos))) = Y := rfl
      rw [heq_f, mat_exp_zero, mat_exp_zero, Matrix.mul_one, Matrix.one_mul] at hm
      exact hm
    have hent_d : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) ((Hneg + Hpos) i j) 0 := fun i j => by
      let eij : Mat 2 →L[ℝ] ℝ :=
        ({ toFun := fun A => A i j
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : Mat 2 →ₗ[ℝ] ℝ).toContinuousLinearMap
      exact eij.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hY_d
    have hd00 := hent_d 0 0; rw [hH_sum] at hd00; simp at hd00
    have hd11 := hent_d 1 1; rw [hH_sum] at hd11; simp at hd11
    have hd01 := hent_d 0 1; rw [hH_sum] at hd01; simp at hd01
    have hd10 := hent_d 1 0; rw [hH_sum] at hd10; simp at hd10
    have hneg_det : ∃ s : ℝ, 0 < s ∧ ((1 : Mat 2) - Y s).det < 0 := by
      have h00_lim : Tendsto (fun s => (Y s 0 0 - 1) / s) (𝓝[>] 0) (𝓝 1) := by
        have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd00).mono_left
          (nhdsWithin_mono 0 fun _ hx => ne_of_gt (Set.mem_Ioi.mp hx))
        simpa [slope_def_field, hY_0, div_eq_inv_mul] using hs
      have h11_lim : Tendsto (fun s => (Y s 1 1 - 1) / s) (𝓝[>] 0) (𝓝 (-2 / ε)) := by
        have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd11).mono_left
          (nhdsWithin_mono 0 fun _ hx => ne_of_gt (Set.mem_Ioi.mp hx))
        simpa [slope_def_field, hY_0, div_eq_inv_mul] using hs
      have h01_lim : Tendsto (fun s => Y s 0 1 / s) (𝓝[>] 0) (𝓝 0) := by
        have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd01).mono_left
          (nhdsWithin_mono 0 fun _ hx => ne_of_gt (Set.mem_Ioi.mp hx))
        simpa [slope_def_field, hY_0, div_eq_inv_mul] using hs
      have h10_lim : Tendsto (fun s => Y s 1 0 / s) (𝓝[>] 0) (𝓝 0) := by
        have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd10).mono_left
          (nhdsWithin_mono 0 fun _ hx => ne_of_gt (Set.mem_Ioi.mp hx))
        simpa [slope_def_field, hY_0, div_eq_inv_mul] using hs
      have hquot_lim : Tendsto (fun s => ((1 : Mat 2) - Y s).det / s ^ 2) (𝓝[>] 0) (𝓝 (-2 / ε)) := by
        have heq : (fun s => ((1 : Mat 2) - Y s).det / s ^ 2) =ᶠ[𝓝[>] 0]
            fun s => ((Y s 0 0 - 1) / s) * ((Y s 1 1 - 1) / s) - (Y s 0 1 / s) * (Y s 1 0 / s) := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hsne : s ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hs)
          simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply, Fin.reduceEq,
            ite_true, ite_false]
          field_simp [hsne]; ring
        rw [tendsto_congr' heq]
        simpa using (h00_lim.mul h11_lim).sub (h01_lim.mul h10_lim)
      have hneg_rate : (-2 / ε) < 0 := div_neg_of_neg_of_pos (by norm_num) hε
      have hev := (hquot_lim.eventually (gt_mem_nhds hneg_rate)).and self_mem_nhdsWithin
      obtain ⟨s, hneg, hspos⟩ := hev.exists
      exact ⟨s, hspos, (div_neg_iff.mp hneg).resolve_left
        (fun h => not_lt_of_ge (sq_nonneg s) h.2) |>.1⟩
    obtain ⟨s, hspos, hdet_neg⟩ := hneg_det
    -- IVT gives a real eigenvalue `lam > 1` of `Y s`
    let p : ℝ → ℝ := fun lam => (lam - Y s 0 0) * (lam - Y s 1 1) - Y s 0 1 * Y s 1 0
    have hp_cont : Continuous p := by continuity
    have hp1 : p 1 < 0 := by
      simpa [p, Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply] using hdet_neg
    let B : ℝ := max 2 (|Y s 0 0| + |Y s 1 1| + |Y s 0 1 * Y s 1 0| + 2)
    have hB1 : 1 ≤ B := by
      linarith [le_max_left 2 (|Y s 0 0| + |Y s 1 1| + |Y s 0 1 * Y s 1 0| + 2)]
    have hpB : 0 ≤ p B := by
      have h1 : 1 ≤ B - Y s 0 0 := by
        linarith [le_abs_self (Y s 0 0),
          le_max_right 2 (|Y s 0 0| + |Y s 1 1| + |Y s 0 1 * Y s 1 0| + 2),
          abs_nonneg (Y s 1 1), abs_nonneg (Y s 0 1 * Y s 1 0)]
      have h2 : |Y s 0 1 * Y s 1 0| + 1 ≤ B - Y s 1 1 := by
        linarith [le_abs_self (Y s 1 1),
          le_max_right 2 (|Y s 0 0| + |Y s 1 1| + |Y s 0 1 * Y s 1 0| + 2),
          abs_nonneg (Y s 0 0)]
      change 0 ≤ (B - Y s 0 0) * (B - Y s 1 1) - Y s 0 1 * Y s 1 0
      nlinarith only [h1, h2, le_abs_self (Y s 0 1 * Y s 1 0), abs_nonneg (Y s 0 1 * Y s 1 0)]
    obtain ⟨lam, hlam_mem, hp_lam⟩ := intermediate_value_Icc hB1 hp_cont.continuousOn ⟨hp1.le, hpB⟩
    have hlam_gt1 : 1 < lam := lt_of_le_of_ne hlam_mem.1 (by intro h; rw [← h] at hp_lam; linarith)
    -- Real eigenvector `v ≠ 0` gives `lam ^ m ≤ ‖(toCLM (Y s)) ^ m‖`, hence `lam ≤ gelfandRadius`
    have hdet0 : (lam • (1 : Mat 2) - Y s).det = 0 := by
      simp [Matrix.det_fin_two, Matrix.sub_apply, p] at hp_lam ⊢
      exact hp_lam
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hYv : Y s *ᵥ v = lam • v := by
      have hsub : (lam • (1 : Mat 2)) *ᵥ v - Y s *ᵥ v = 0 := by
        rw [← Matrix.sub_mulVec]; exact hv_ker
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hsub
      exact (sub_eq_zero.mp hsub).symm
    have hpow_v : ∀ m : ℕ, (Y s ^ m) *ᵥ v = (lam ^ m) • v := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hYv, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
    have hv_lp_ne : (WithLp.toLp 2 v : State 2) ≠ 0 := by
      intro h; apply hv_ne; exact congrArg WithLp.ofLp h
    have hle_pow : ∀ m : ℕ, lam ^ m ≤ ‖(toCLM (Y s)) ^ m‖ := fun m => by
      rw [← toCLM_pow, norm_toCLM]
      have h := (toCLM (Y s ^ m)).le_opNorm (WithLp.toLp 2 v)
      have heq : toCLM (Y s ^ m) (WithLp.toLp 2 v) = (lam ^ m) • WithLp.toLp 2 v := by
        ext j; exact congrFun (hpow_v m) j
      rw [heq, norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith) m)] at h
      exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hv_lp_ne)
    have hgr : 1 < gelfandRadius (toCLM (Y s)) := by
      refine hlam_gt1.trans_le (ge_of_tendsto (tendsto_gelfandRadius (toCLM (Y s))) ?_)
      filter_upwards [eventually_ge_atTop 1] with m hm
      have h := Real.rpow_le_rpow (pow_nonneg (by linarith) m) (hle_pow m)
        (inv_nonneg.mpr (Nat.cast_nonneg m))
      rwa [← Real.rpow_natCast lam m, ← Real.rpow_mul (by linarith),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at h
    let w : Word ex52_K :=
      [(⟨ex52_mode 1, Or.inl rfl⟩, ⟨s, hspos⟩), (⟨ex52_mode (-1), Or.inr rfl⟩, ⟨s, hspos⟩)]
    have hY_eq : product (physical ε) w = Y s := by
      simp [w, Y, Hpos, Hneg, product, R, ex52_mode]
    have hdur : duration w = 2 * s := by simp [w, duration]; ring
    have h1 := periodic_word_le_exponent ex52_model.2.1 (ε := ε) w (by rw [hdur]; linarith)
    have h2 : (0 : EReal) ≤
        ((ENNReal.ofReal (gelfandRadius (toCLM (product (physical ε) w)))).log /
          (duration w : EReal)) := by
      rw [hY_eq, hdur]
      exact (SwitchedDAE.le_log_rate (by linarith)).mpr
        (by rw [zero_mul, Real.exp_zero]; exact ENNReal.ofReal_le_ofReal hgr.le)
    exact h2.trans h1
  have hl_ge : (0 : EReal) ≤ (l : EReal) :=
    ge_of_tendsto hl_tend (Filter.mem_of_superset self_mem_nhdsWithin fun ε hε => hnonneg ε hε)
  have hlt : ((-1 / 2 : ℝ) : EReal) < (0 : EReal) := EReal.coe_lt_coe_iff.mpr (by norm_num)
  exact lt_of_le_of_lt htilde_le (lt_of_lt_of_le hlt hl_ge)

end ImpulsiveProof

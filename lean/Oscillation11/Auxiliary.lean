module
public import Oscillation11.Profile
public import Impulsive.MatrixExp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Auxiliary 14-dimensional flow, compression (3.2), rate `q_aux` (3.3), and Lemma 3.1 norm `N_ε`

On `Fin 14` arranged as 7 pairs `(x, a, b, c, v, e, f)` (`0..1, 2..3, 4..5, 6..7, 8..9, 10..11, 12..13`):
- Defines rational matrices `F_aux`, `A_aux`, `B_aux ε = F_aux + ε • A_aux`,
  `J_aux : Rect 14 2`, `H_aux : Rect 2 14`, `Q_aux = J_aux * H_aux`.
- Proves `H_aux * J_aux = 1`, `Q_aux² = Q_aux`, `‖A_aux‖ ≤ 9/8`, `‖J_aux‖ ≤ √3`, `‖H_aux‖ ≤ √3`.
- Computes the explicit shifted flow `Φ_aux ε s = exp (s • (B_aux ε + (ε / 8) • 1))` by ODE uniqueness.
- Proves `‖Φ_aux ε s‖ ≤ 1` for `0 ≤ ε ≤ 1, s ≥ 0` and the compression formula (3.2).
- Defines `q_aux ε` (3.3), proves `-1/8 ≤ q_aux ε ≤ 1/8`, the conjugated 2×2 bound,
  Lemma 3.1 (`exists_aux_norm`), and the log-comparison (3.8b).
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace ImpulsiveProof

/-! ### Helper: matrix ODE uniqueness -/

/-- If `Φ 0 = 1` and `Φ'(s) = M * Φ(s)` for all `s`, then `Φ s = exp (s • M)`. -/
lemma mat_exp_eq_of_ode {n : ℕ} [NeZero n] (M : Mat n) (Φ : ℝ → Mat n)
    (h0 : Φ 0 = 1) (hd : ∀ s : ℝ, HasDerivAt Φ (M * Φ s) s) (s : ℝ) :
    Φ s = exp (s • M) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat n)
  let g : ℝ → Mat n := fun u => exp ((-u) • M) * Φ u
  have hg_d : ∀ u : ℝ, HasDerivAt g 0 u := fun u => by
    have h1 : HasDerivAt (fun t : ℝ => exp ((-t) • M)) (exp ((-u) • M) * (-M)) u := by
      have ha : HasDerivAt (fun t : ℝ => (-t) • M) (-M) u := by
        simpa using (hasDerivAt_neg u).smul_const M
      have he : HasDerivAt (fun t : ℝ => exp (t • (-M))) (exp (u • (-M)) * (-M)) u :=
        hasDerivAt_exp_smul_right (-M) u
      simpa [neg_smul, smul_neg] using he
    have hm := h1.mul (hd u)
    convert hm using 1
    simp [Matrix.mul_assoc]
  have hconst : g s = g 0 := is_const_of_deriv_eq_zero (fun u => (hg_d u).differentiableAt)
    (fun u => (hg_d u).deriv) s 0
  have hg0 : g 0 = 1 := by simp [g, h0, NormedSpace.exp_zero]
  rw [hg0] at hconst
  have hinv : exp (s • M) * exp ((-s) • M) = 1 := mat_exp_mul_neg M s
  calc Φ s = 1 * Φ s := (Matrix.one_mul _).symm
    _ = (exp (s • M) * exp ((-s) • M)) * Φ s := by rw [hinv]
    _ = exp (s • M) * g s := by simp only [g, Matrix.mul_assoc]
    _ = exp (s • M) := by rw [hconst, Matrix.mul_one]

/-- Helper: `c • 1` has matrix exponential `Real.exp c • 1`. -/
private lemma mat_exp_smul_one {n : ℕ} [NeZero n] (c : ℝ) :
    exp (c • (1 : Mat n)) = Real.exp c • (1 : Mat n) := by
  have h := mat_exp_eq_of_ode (c • (1 : Mat n)) (fun s => Real.exp (c * s) • (1 : Mat n))
    (by simp) (fun s => by
      have hd : HasDerivAt (fun t : ℝ => Real.exp (c * t)) (c * Real.exp (c * s)) s := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id s).const_mul c)
      convert hd.smul_const (1 : Mat n) using 1
      simp [smul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, mul_comm]) 1
  simpa using h.symm

/-- Helper: bound the Euclidean L2 operator norm of any rectangular real matrix. -/
private lemma rect_l2_opNorm_le_of_sq {m n : ℕ} (A : Rect m n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℝ (Fin n),
      ∑ i : Fin m, (∑ j : Fin n, A i j * x.ofLp j) ^ 2 ≤ (C * ‖x‖) ^ 2) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  have hsq : ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    simpa [EuclideanSpace.norm_sq_eq, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct] using h x
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg x))

/-! ### Explicit rational 14×14 matrices (`g = ω = 1/8`) -/

def F_aux : Mat 14 := Matrix.of fun i j =>
  match i.val, j.val with
  -- a' = -2 a (2, 3)
  | 2, 2 => -2 | 3, 3 => -2
  -- b' = -2 b + a (4, 5)
  | 4, 4 => -2 | 5, 5 => -2 | 4, 2 => 1 | 5, 3 => 1
  -- c' = D₀ c (6, 7), D₀ = [[-1, -1/8], [1/8, -1]]
  | 6, 6 => -1 | 6, 7 => -1/8 | 7, 6 => 1/8 | 7, 7 => -1
  -- v' = D₀ v + c (8, 9)
  | 8, 8 => -1 | 8, 9 => -1/8 | 9, 8 => 1/8 | 9, 9 => -1 | 8, 6 => 1 | 9, 7 => 1
  -- e' = D₀ e (10, 11)
  | 10, 10 => -1 | 10, 11 => -1/8 | 11, 10 => 1/8 | 11, 11 => -1
  -- f' = D₀ f (12, 13)
  | 12, 12 => -1 | 12, 13 => -1/8 | 13, 12 => 1/8 | 13, 13 => -1
  | _, _ => 0

def E_fe : Mat 14 := Matrix.of fun i j =>
  match i.val, j.val with
  | 12, 10 => 1 | 13, 11 => 1
  | _, _ => 0

def A_aux : Mat 14 := -(1 / 8 : ℝ) • (1 : Mat 14) + E_fe

def B_aux (ε : ℝ) : Mat 14 := F_aux + ε • A_aux

def J_aux : Rect 14 2 := Matrix.of fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 1, 1 => 1
  | 2, 0 => 1 | 3, 1 => 1
  | 6, 1 => 1
  | 10, 0 => 1
  | _, _ => 0

def H_aux : Rect 2 14 := Matrix.of fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 0, 4 => -1 | 0, 8 => 1
  | 1, 1 => 1 | 1, 5 => -1 | 1, 12 => 1
  | _, _ => 0

def Q_aux : Mat 14 := J_aux * H_aux

lemma rationalEntries_F_aux : RationalEntries F_aux := fun i j => by
  dsimp only [F_aux, Matrix.of_apply]
  split
  · exact ⟨-2, by norm_num⟩
  · exact ⟨-2, by norm_num⟩
  · exact ⟨-2, by norm_num⟩
  · exact ⟨-2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨-1/8, by norm_num⟩
  · exact ⟨1/8, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨-1/8, by norm_num⟩
  · exact ⟨1/8, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨-1/8, by norm_num⟩
  · exact ⟨1/8, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨-1/8, by norm_num⟩
  · exact ⟨1/8, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨0, by norm_num⟩

lemma rationalEntries_A_aux : RationalEntries A_aux := fun i j => by
  have h1 : ∃ q : ℚ, (1 : Mat 14) i j = (q : ℝ) := by
    by_cases h : i = j
    · subst h; exact ⟨1, by simp [Matrix.one_apply]⟩
    · exact ⟨0, by simp [Matrix.one_apply, h]⟩
  have hE : ∃ q : ℚ, E_fe i j = (q : ℝ) := by
    dsimp only [E_fe, Matrix.of_apply]
    split
    · exact ⟨1, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  obtain ⟨q1, hq1⟩ := h1
  obtain ⟨q2, hq2⟩ := hE
  refine ⟨-(1 / 8) * q1 + q2, ?_⟩
  simp only [A_aux, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hq1, hq2]
  push_cast; ring

lemma rationalEntries_Q_aux : RationalEntries Q_aux := fun i j => by
  have hJ : ∀ a b, ∃ q : ℚ, J_aux a b = (q : ℝ) := fun a b => by
    dsimp only [J_aux, Matrix.of_apply]
    split
    · exact ⟨1, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  have hH : ∀ a b, ∃ q : ℚ, H_aux a b = (q : ℝ) := fun a b => by
    dsimp only [H_aux, Matrix.of_apply]
    split
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  have hsum : ∀ (s : Finset (Fin 2)), ∃ q : ℚ, (∑ k ∈ s, J_aux i k * H_aux k j) = (q : ℝ) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert k s hk ih =>
      obtain ⟨q1, h1⟩ := hJ i k; obtain ⟨q2, h2⟩ := hH k j; obtain ⟨q3, h3⟩ := ih
      exact ⟨q1 * q2 + q3, by rw [Finset.sum_insert hk, h1, h2, h3]; push_cast; ring⟩
  simpa [Q_aux, Matrix.mul_apply] using hsum Finset.univ

lemma H_aux_mul_J_aux : H_aux * J_aux = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [H_aux, J_aux, Matrix.mul_apply, Fin.sum_univ_succ]

lemma Q_aux_idem : Q_aux * Q_aux = Q_aux := by
  simp only [Q_aux, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc H_aux J_aux H_aux, H_aux_mul_J_aux, Matrix.one_mul]

lemma norm_E_fe_le : ‖E_fe‖ ≤ 1 := by
  refine rect_l2_opNorm_le_of_sq E_fe zero_le_one fun w => ?_
  rw [one_mul, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ, Fin.sum_univ_zero, E_fe, Matrix.of_apply,
    add_zero, zero_mul, one_mul, zero_add]
  norm_num
  nlinarith only [sq_nonneg (w.ofLp 0), sq_nonneg (w.ofLp 1), sq_nonneg (w.ofLp 2),
    sq_nonneg (w.ofLp 3), sq_nonneg (w.ofLp 4), sq_nonneg (w.ofLp 5),
    sq_nonneg (w.ofLp 6), sq_nonneg (w.ofLp 7), sq_nonneg (w.ofLp 8),
    sq_nonneg (w.ofLp 9), sq_nonneg (w.ofLp 12), sq_nonneg (w.ofLp 13)]

lemma norm_A_aux_le : ‖A_aux‖ ≤ 9 / 8 := by
  unfold A_aux
  calc ‖-(1 / 8 : ℝ) • (1 : Mat 14) + E_fe‖
      ≤ ‖-(1 / 8 : ℝ) • (1 : Mat 14)‖ + ‖E_fe‖ := norm_add_le _ _
    _ ≤ (1 / 8) * 1 + 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        exact add_le_add (mul_le_mul_of_nonneg_left (by simp) (by norm_num)) norm_E_fe_le
    _ = 9 / 8 := by norm_num

lemma norm_J_aux_le : ‖J_aux‖ ≤ Real.sqrt 3 := by
  refine rect_l2_opNorm_le_of_sq J_aux (Real.sqrt_nonneg 3) fun ξ => ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ, Fin.sum_univ_zero, J_aux, Matrix.of_apply,
    add_zero, zero_mul, one_mul, zero_add]
  norm_num; linarith

lemma norm_H_aux_le : ‖H_aux‖ ≤ Real.sqrt 3 := by
  refine rect_l2_opNorm_le_of_sq H_aux (Real.sqrt_nonneg 3) fun w => ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ, Fin.sum_univ_zero, H_aux, Matrix.of_apply,
    add_zero, zero_mul, one_mul, neg_mul, zero_add]
  norm_num
  nlinarith only [sq_nonneg (w.ofLp 0 + w.ofLp 4), sq_nonneg (w.ofLp 0 - w.ofLp 8),
    sq_nonneg (w.ofLp 4 + w.ofLp 8), sq_nonneg (w.ofLp 1 + w.ofLp 5),
    sq_nonneg (w.ofLp 1 - w.ofLp 12), sq_nonneg (w.ofLp 5 + w.ofLp 12),
    sq_nonneg (w.ofLp 2), sq_nonneg (w.ofLp 3), sq_nonneg (w.ofLp 6),
    sq_nonneg (w.ofLp 7), sq_nonneg (w.ofLp 9), sq_nonneg (w.ofLp 10),
    sq_nonneg (w.ofLp 11), sq_nonneg (w.ofLp 13)]

/-! ### Explicit shifted auxiliary flow `Φ_aux ε s = exp (s • (B_aux ε + (ε / 8) • 1))` -/

def Φ_aux (ε s : ℝ) : Mat 14 :=
  let e2 := Real.exp (-2 * s)
  let c := Real.exp (-s) * Real.cos (s / 8)
  let sn := Real.exp (-s) * Real.sin (s / 8)
  Matrix.of fun i j =>
    match i.val, j.val with
    -- x
    | 0, 0 => 1 | 1, 1 => 1
    -- a, b
    | 2, 2 => e2 | 3, 3 => e2
    | 4, 2 => s * e2 | 5, 3 => s * e2 | 4, 4 => e2 | 5, 5 => e2
    -- c, v
    | 6, 6 => c | 6, 7 => -sn | 7, 6 => sn | 7, 7 => c
    | 8, 6 => s * c | 8, 7 => -s * sn | 9, 6 => s * sn | 9, 7 => s * c
    | 8, 8 => c | 8, 9 => -sn | 9, 8 => sn | 9, 9 => c
    -- e, f
    | 10, 10 => c | 10, 11 => -sn | 11, 10 => sn | 11, 11 => c
    | 12, 10 => ε * s * c | 12, 11 => -ε * s * sn | 13, 10 => ε * s * sn | 13, 11 => ε * s * c
    | 12, 12 => c | 12, 13 => -sn | 13, 12 => sn | 13, 13 => c
    | _, _ => 0

lemma B_aux_shifted_eq (ε : ℝ) : B_aux ε + (ε / 8 : ℝ) • (1 : Mat 14) = F_aux + ε • E_fe := by
  ext i j; simp [B_aux, A_aux, smul_add, smul_smul]; ring

private def M_x : Mat 14 := Matrix.of fun i j =>
  match i.val, j.val with | 0, 0 => 1 | 1, 1 => 1 | _, _ => 0

private def M_e2 : Mat 14 := Matrix.of fun i j =>
  match i.val, j.val with | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1 | 5, 5 => 1 | _, _ => 0

private def M_se2 : Mat 14 := Matrix.of fun i j =>
  match i.val, j.val with | 4, 2 => 1 | 5, 3 => 1 | _, _ => 0

private def M_c : Mat 14 := Matrix.of fun i j =>
  match i.val, j.val with
  | 6, 6 => 1 | 7, 7 => 1 | 8, 8 => 1 | 9, 9 => 1
  | 10, 10 => 1 | 11, 11 => 1 | 12, 12 => 1 | 13, 13 => 1 | _, _ => 0

private def M_sn : Mat 14 := Matrix.of fun i j =>
  match i.val, j.val with
  | 6, 7 => -1 | 7, 6 => 1 | 8, 9 => -1 | 9, 8 => 1
  | 10, 11 => -1 | 11, 10 => 1 | 12, 13 => -1 | 13, 12 => 1 | _, _ => 0

private def M_sc : Mat 14 := Matrix.of fun i j =>
  match i.val, j.val with | 8, 6 => 1 | 9, 7 => 1 | _, _ => 0

private def M_ssn : Mat 14 := Matrix.of fun i j =>
  match i.val, j.val with | 8, 7 => -1 | 9, 6 => 1 | _, _ => 0

private def M_essn : Mat 14 := Matrix.of fun i j =>
  match i.val, j.val with | 12, 11 => -1 | 13, 10 => 1 | _, _ => 0

private lemma Φ_aux_eq_comb (ε s : ℝ) :
    Φ_aux ε s =
      M_x +
      Real.exp (-2 * s) • M_e2 +
      (s * Real.exp (-2 * s)) • M_se2 +
      (Real.exp (-s) * Real.cos (s / 8)) • M_c +
      (Real.exp (-s) * Real.sin (s / 8)) • M_sn +
      (s * (Real.exp (-s) * Real.cos (s / 8))) • M_sc +
      (s * (Real.exp (-s) * Real.sin (s / 8))) • M_ssn +
      (ε * (s * (Real.exp (-s) * Real.cos (s / 8)))) • E_fe +
      (ε * (s * (Real.exp (-s) * Real.sin (s / 8)))) • M_essn := by
  ext i j
  dsimp only [Φ_aux, M_x, M_e2, M_se2, M_c, M_sn, M_sc, M_ssn, E_fe, M_essn,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  fin_cases i <;>
    (simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
     rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨
       j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨
       j.val = 12 ∨ j.val = 13) with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
       simp [h] <;> ring)

lemma Φ_aux_zero (ε : ℝ) : Φ_aux ε 0 = 1 := by
  rw [Φ_aux_eq_comb]
  simp only [mul_zero, zero_div, Real.exp_zero, Real.cos_zero, Real.sin_zero,
    one_smul, zero_smul, add_zero, zero_add]
  ext i j
  simp only [M_x, M_e2, M_c, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply]
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
    i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨
    i.val = 12 ∨ i.val = 13) with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;>
    (by_cases h : i = j
     · subst h; simp [hi]
     · have hj : j.val ≠ i.val := fun he => h (Fin.ext he.symm)
       simp [hi, h, hj]; try (split <;> simp_all))

private lemma F_aux_mul_apply (X : Mat 14) (i j : Fin 14) :
    (F_aux * X) i j =
      match i.val with
      | 2 => -2 * X 2 j | 3 => -2 * X 3 j
      | 4 => X 2 j - 2 * X 4 j | 5 => X 3 j - 2 * X 5 j
      | 6 => -X 6 j - (1 / 8) * X 7 j | 7 => (1 / 8) * X 6 j - X 7 j
      | 8 => X 6 j - X 8 j - (1 / 8) * X 9 j | 9 => X 7 j + (1 / 8) * X 8 j - X 9 j
      | 10 => -X 10 j - (1 / 8) * X 11 j | 11 => (1 / 8) * X 10 j - X 11 j
      | 12 => -X 12 j - (1 / 8) * X 13 j | 13 => (1 / 8) * X 12 j - X 13 j
      | _ => 0 := by
  fin_cases i <;>
    simp [F_aux, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private lemma E_fe_mul_apply (X : Mat 14) (i j : Fin 14) :
    (E_fe * X) i j =
      match i.val with
      | 12 => X 10 j | 13 => X 11 j | _ => 0 := by
  fin_cases i <;> simp [E_fe, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma F_aux_mul_M_x : F_aux * M_x = 0 := by
  ext i j; rw [F_aux_mul_apply]; fin_cases i <;> simp [M_x]

private lemma F_aux_mul_M_e2 : F_aux * M_e2 = (-2 : ℝ) • M_e2 + M_se2 := by
  ext i j; rw [F_aux_mul_apply]; fin_cases i <;>
    simp [M_e2, M_se2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;>
    (try (by_cases hj : j.val = 2 <;> by_cases hj4 : j.val = 4 <;> simp [hj, hj4] <;> ring)) <;>
    (try (by_cases hj : j.val = 3 <;> by_cases hj5 : j.val = 5 <;> simp [hj, hj5] <;> ring))

private lemma F_aux_mul_M_se2 : F_aux * M_se2 = (-2 : ℝ) • M_se2 := by
  ext i j; rw [F_aux_mul_apply]; fin_cases i <;>
    simp [M_se2, Matrix.smul_apply, smul_eq_mul] <;> ring

private lemma F_aux_mul_M_c : F_aux * M_c = -M_c + (1 / 8 : ℝ) • M_sn + M_sc := by
  ext i j; rw [F_aux_mul_apply]
  rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨
    j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨
    j.val = 12 ∨ j.val = 13) with hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj <;>
    (fin_cases i <;> simp [M_c, M_sn, M_sc, hj, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] <;> ring)

private lemma F_aux_mul_M_sn : F_aux * M_sn = -M_sn - (1 / 8 : ℝ) • M_c + M_ssn := by
  ext i j; rw [F_aux_mul_apply]
  rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨
    j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨
    j.val = 12 ∨ j.val = 13) with hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj <;>
    (fin_cases i <;> simp [M_c, M_sn, M_ssn, hj, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] <;> ring)

private lemma F_aux_mul_M_sc : F_aux * M_sc = -M_sc + (1 / 8 : ℝ) • M_ssn := by
  ext i j; rw [F_aux_mul_apply]
  rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨
    j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨
    j.val = 12 ∨ j.val = 13) with hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj <;>
    (fin_cases i <;> simp [M_sc, M_ssn, hj, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] <;> ring)

private lemma F_aux_mul_M_ssn : F_aux * M_ssn = -M_ssn - (1 / 8 : ℝ) • M_sc := by
  ext i j; rw [F_aux_mul_apply]
  rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨
    j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨
    j.val = 12 ∨ j.val = 13) with hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj <;>
    (fin_cases i <;> simp [M_sc, M_ssn, hj, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] <;> ring)

private lemma F_aux_mul_E_fe : F_aux * E_fe = -E_fe + (1 / 8 : ℝ) • M_essn := by
  ext i j; rw [F_aux_mul_apply]
  rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨
    j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨
    j.val = 12 ∨ j.val = 13) with hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj <;>
    (fin_cases i <;> simp [E_fe, M_essn, hj, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] <;> ring)

private lemma F_aux_mul_M_essn : F_aux * M_essn = -M_essn - (1 / 8 : ℝ) • E_fe := by
  ext i j; rw [F_aux_mul_apply]; fin_cases i <;>
    (simp [E_fe, M_essn, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul];
     try (split <;> simp_all <;> ring))

private lemma E_fe_mul_M_x : E_fe * M_x = 0 := by
  ext i j; rw [E_fe_mul_apply]; fin_cases i <;> simp [M_x]

private lemma E_fe_mul_M_e2 : E_fe * M_e2 = 0 := by
  ext i j; rw [E_fe_mul_apply]; fin_cases i <;> simp [M_e2]

private lemma E_fe_mul_M_se2 : E_fe * M_se2 = 0 := by
  ext i j; rw [E_fe_mul_apply]; fin_cases i <;> simp [M_se2]

private lemma E_fe_mul_M_c : E_fe * M_c = E_fe := by
  ext i j; rw [E_fe_mul_apply]; fin_cases i <;> (simp [M_c, E_fe]; try (split <;> simp_all))

private lemma E_fe_mul_M_sn : E_fe * M_sn = M_essn := by
  ext i j; rw [E_fe_mul_apply]; fin_cases i <;> (simp [M_sn, M_essn]; try (split <;> simp_all))

private lemma E_fe_mul_M_sc : E_fe * M_sc = 0 := by
  ext i j; rw [E_fe_mul_apply]; fin_cases i <;> simp [M_sc]

private lemma E_fe_mul_M_ssn : E_fe * M_ssn = 0 := by
  ext i j; rw [E_fe_mul_apply]; fin_cases i <;> simp [M_ssn]

private lemma E_fe_mul_E_fe : E_fe * E_fe = 0 := by
  ext i j; rw [E_fe_mul_apply]; fin_cases i <;> simp [E_fe]

private lemma E_fe_mul_M_essn : E_fe * M_essn = 0 := by
  ext i j; rw [E_fe_mul_apply]; fin_cases i <;> simp [M_essn]

lemma hasDerivAt_Φ_aux (ε s : ℝ) : HasDerivAt (Φ_aux ε) ((F_aux + ε • E_fe) * Φ_aux ε s) s := by
  have he2 : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (-2 * Real.exp (-2 * s)) s := by
    have := (Real.hasDerivAt_exp (-2 * s)).comp s ((hasDerivAt_id s).const_mul (-2))
    simpa [Function.comp_def, mul_comm] using this
  have he1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
    have := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    simpa [Function.comp_def] using this
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (t / 8)) (-(1 / 8) * Real.sin (s / 8)) s := by
    have := (Real.hasDerivAt_cos (s / 8)).comp s ((hasDerivAt_id s).div_const 8)
    simpa [Function.comp_def, mul_comm, div_eq_mul_inv] using this
  have hsin : HasDerivAt (fun t : ℝ => Real.sin (t / 8)) ((1 / 8) * Real.cos (s / 8)) s := by
    have := (Real.hasDerivAt_sin (s / 8)).comp s ((hasDerivAt_id s).div_const 8)
    simpa [Function.comp_def, mul_comm, div_eq_mul_inv] using this
  have hc : HasDerivAt (fun t : ℝ => Real.exp (-t) * Real.cos (t / 8))
      (-(Real.exp (-s) * Real.cos (s / 8)) - (1 / 8) * (Real.exp (-s) * Real.sin (s / 8))) s := by
    convert he1.mul hcos using 1; ring
  have hsn : HasDerivAt (fun t : ℝ => Real.exp (-t) * Real.sin (t / 8))
      (-(Real.exp (-s) * Real.sin (s / 8)) + (1 / 8) * (Real.exp (-s) * Real.cos (s / 8))) s := by
    convert he1.mul hsin using 1; ring
  have hse2 : HasDerivAt (fun t : ℝ => t * Real.exp (-2 * t))
      (Real.exp (-2 * s) - 2 * s * Real.exp (-2 * s)) s := by
    convert (hasDerivAt_id' s).mul he2 using 1; ring
  have hsc : HasDerivAt (fun t : ℝ => t * (Real.exp (-t) * Real.cos (t / 8)))
      (Real.exp (-s) * Real.cos (s / 8) - s * (Real.exp (-s) * Real.cos (s / 8)) -
        (1 / 8) * (s * (Real.exp (-s) * Real.sin (s / 8)))) s := by
    convert (hasDerivAt_id' s).mul hc using 1; ring
  have hssn : HasDerivAt (fun t : ℝ => t * (Real.exp (-t) * Real.sin (t / 8)))
      (Real.exp (-s) * Real.sin (s / 8) - s * (Real.exp (-s) * Real.sin (s / 8)) +
        (1 / 8) * (s * (Real.exp (-s) * Real.cos (s / 8)))) s := by
    convert (hasDerivAt_id' s).mul hsn using 1; ring
  have hcomb : HasDerivAt (fun t : ℝ =>
      M_x +
      Real.exp (-2 * t) • M_e2 +
      (t * Real.exp (-2 * t)) • M_se2 +
      (Real.exp (-t) * Real.cos (t / 8)) • M_c +
      (Real.exp (-t) * Real.sin (t / 8)) • M_sn +
      (t * (Real.exp (-t) * Real.cos (t / 8))) • M_sc +
      (t * (Real.exp (-t) * Real.sin (t / 8))) • M_ssn +
      (ε * (t * (Real.exp (-t) * Real.cos (t / 8)))) • E_fe +
      (ε * (t * (Real.exp (-t) * Real.sin (t / 8)))) • M_essn)
      (0 +
      (-2 * Real.exp (-2 * s)) • M_e2 +
      (Real.exp (-2 * s) - 2 * s * Real.exp (-2 * s)) • M_se2 +
      (-(Real.exp (-s) * Real.cos (s / 8)) - (1 / 8) * (Real.exp (-s) * Real.sin (s / 8))) • M_c +
      (-(Real.exp (-s) * Real.sin (s / 8)) + (1 / 8) * (Real.exp (-s) * Real.cos (s / 8))) • M_sn +
      (Real.exp (-s) * Real.cos (s / 8) - s * (Real.exp (-s) * Real.cos (s / 8)) -
        (1 / 8) * (s * (Real.exp (-s) * Real.sin (s / 8)))) • M_sc +
      (Real.exp (-s) * Real.sin (s / 8) - s * (Real.exp (-s) * Real.sin (s / 8)) +
        (1 / 8) * (s * (Real.exp (-s) * Real.cos (s / 8)))) • M_ssn +
      (ε * (Real.exp (-s) * Real.cos (s / 8) - s * (Real.exp (-s) * Real.cos (s / 8)) -
        (1 / 8) * (s * (Real.exp (-s) * Real.sin (s / 8))))) • E_fe +
      (ε * (Real.exp (-s) * Real.sin (s / 8) - s * (Real.exp (-s) * Real.sin (s / 8)) +
        (1 / 8) * (s * (Real.exp (-s) * Real.cos (s / 8))))) • M_essn) s :=
    ((((((((hasDerivAt_const s M_x).add (he2.smul_const M_e2)).add
      (hse2.smul_const M_se2)).add (hc.smul_const M_c)).add
      (hsn.smul_const M_sn)).add (hsc.smul_const M_sc)).add
      (hssn.smul_const M_ssn)).add ((hsc.const_mul ε).smul_const E_fe)).add
      ((hssn.const_mul ε).smul_const M_essn)
  have hfun : Φ_aux ε = fun t : ℝ =>
      M_x +
      Real.exp (-2 * t) • M_e2 +
      (t * Real.exp (-2 * t)) • M_se2 +
      (Real.exp (-t) * Real.cos (t / 8)) • M_c +
      (Real.exp (-t) * Real.sin (t / 8)) • M_sn +
      (t * (Real.exp (-t) * Real.cos (t / 8))) • M_sc +
      (t * (Real.exp (-t) * Real.sin (t / 8))) • M_ssn +
      (ε * (t * (Real.exp (-t) * Real.cos (t / 8)))) • E_fe +
      (ε * (t * (Real.exp (-t) * Real.sin (t / 8)))) • M_essn := funext (Φ_aux_eq_comb ε)
  rw [hfun]
  convert hcomb using 1
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    F_aux_mul_M_x, F_aux_mul_M_e2, F_aux_mul_M_se2, F_aux_mul_M_c, F_aux_mul_M_sn,
    F_aux_mul_M_sc, F_aux_mul_M_ssn, F_aux_mul_E_fe, F_aux_mul_M_essn,
    E_fe_mul_M_x, E_fe_mul_M_e2, E_fe_mul_M_se2, E_fe_mul_M_c, E_fe_mul_M_sn,
    E_fe_mul_M_sc, E_fe_mul_M_ssn, E_fe_mul_E_fe, E_fe_mul_M_essn,
    smul_zero, zero_add, add_zero]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.zero_apply, smul_eq_mul]
  ring

lemma exp_B_aux_shifted (ε s : ℝ) : exp (s • (B_aux ε + (ε / 8 : ℝ) • (1 : Mat 14))) = Φ_aux ε s := by
  rw [B_aux_shifted_eq]
  exact (mat_exp_eq_of_ode (F_aux + ε • E_fe) (Φ_aux ε) (Φ_aux_zero ε) (hasDerivAt_Φ_aux ε) s).symm

lemma exp_B_aux_eq (ε s : ℝ) : exp (s • B_aux ε) = Real.exp (-ε * s / 8) • Φ_aux ε s := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (Mat 14)
  have hsplit : s • B_aux ε = (-ε * s / 8) • (1 : Mat 14) + s • (B_aux ε + (ε / 8 : ℝ) • 1) := by
    ext i j; simp [smul_add, smul_smul]; ring
  have hcomm : Commute ((-ε * s / 8) • (1 : Mat 14)) (s • (B_aux ε + (ε / 8 : ℝ) • 1)) :=
    (Commute.one_left _).smul_left _ |>.smul_right _
  rw [hsplit, exp_add_of_commute hcomm, mat_exp_smul_one, exp_B_aux_shifted,
    Matrix.smul_mul, Matrix.one_mul]

private lemma Φ_aux_row_sum (ε s : ℝ) (x : EuclideanSpace ℝ (Fin 14)) (i : Fin 14) :
    let e2 := Real.exp (-2 * s)
    let c := Real.exp (-s) * Real.cos (s / 8)
    let sn := Real.exp (-s) * Real.sin (s / 8)
    ∑ j : Fin 14, Φ_aux ε s i j * x.ofLp j =
      match i.val with
      | 0 => x.ofLp 0 | 1 => x.ofLp 1
      | 2 => e2 * x.ofLp 2 | 3 => e2 * x.ofLp 3
      | 4 => s * e2 * x.ofLp 2 + e2 * x.ofLp 4
      | 5 => s * e2 * x.ofLp 3 + e2 * x.ofLp 5
      | 6 => c * x.ofLp 6 - sn * x.ofLp 7
      | 7 => sn * x.ofLp 6 + c * x.ofLp 7
      | 8 => s * c * x.ofLp 6 - s * sn * x.ofLp 7 + c * x.ofLp 8 - sn * x.ofLp 9
      | 9 => s * sn * x.ofLp 6 + s * c * x.ofLp 7 + sn * x.ofLp 8 + c * x.ofLp 9
      | 10 => c * x.ofLp 10 - sn * x.ofLp 11
      | 11 => sn * x.ofLp 10 + c * x.ofLp 11
      | 12 => ε * s * c * x.ofLp 10 - ε * s * sn * x.ofLp 11 + c * x.ofLp 12 - sn * x.ofLp 13
      | 13 => ε * s * sn * x.ofLp 10 + ε * s * c * x.ofLp 11 + sn * x.ofLp 12 + c * x.ofLp 13
      | _ => 0 := by
  fin_cases i <;>
    simp [Φ_aux, Fin.sum_univ_succ, Fin.sum_univ_zero] <;> ring

private lemma aux_blk_shear (a₁ a₂ b₁ b₂ s t : ℝ) (ht0 : 0 ≤ t) (hts : t ≤ s) :
    (a₁ ^ 2 + a₂ ^ 2) + ((t * a₁ + b₁) ^ 2 + (t * a₂ + b₂) ^ 2) ≤
      (1 + s) ^ 2 * (a₁ ^ 2 + a₂ ^ 2 + b₁ ^ 2 + b₂ ^ 2) := by
  have h1 : (t * a₁ + b₁) ^ 2 ≤ (1 + t) * (t * a₁ ^ 2 + b₁ ^ 2) := by nlinarith [sq_nonneg (a₁ - b₁)]
  have h2 : (t * a₂ + b₂) ^ 2 ≤ (1 + t) * (t * a₂ ^ 2 + b₂ ^ 2) := by nlinarith [sq_nonneg (a₂ - b₂)]
  have h3 : (a₁ ^ 2 + a₂ ^ 2) + ((t * a₁ + b₁) ^ 2 + (t * a₂ + b₂) ^ 2) ≤
      (1 + t) ^ 2 * (a₁ ^ 2 + a₂ ^ 2 + b₁ ^ 2 + b₂ ^ 2) := by
    nlinarith [sq_nonneg a₁, sq_nonneg a₂, sq_nonneg b₁, sq_nonneg b₂, sq_nonneg t]
  exact h3.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))

private lemma aux_rot_sq (p q θ : ℝ) :
    (Real.cos θ * p - Real.sin θ * q) ^ 2 + (Real.sin θ * p + Real.cos θ * q) ^ 2 = p ^ 2 + q ^ 2 := by
  nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma aux_cs_bound (s c₀ c₁ v₀ v₁ t : ℝ) (hs : 0 ≤ s) (ht0 : 0 ≤ t) (hts : t ≤ s) :
    let cs := Real.exp (-s) * Real.cos (s / 8)
    let sn := Real.exp (-s) * Real.sin (s / 8)
    ((cs * c₀ - sn * c₁) ^ 2 + (sn * c₀ + cs * c₁) ^ 2) +
    ((t * cs * c₀ - t * sn * c₁ + cs * v₀ - sn * v₁) ^ 2 +
     (t * sn * c₀ + t * cs * c₁ + sn * v₀ + cs * v₁) ^ 2) ≤
      c₀ ^ 2 + c₁ ^ 2 + v₀ ^ 2 + v₁ ^ 2 := by
  have he1 : (1 + s) * Real.exp (-s) ≤ 1 := by
    rw [Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos s)).mpr (by linarith [Real.add_one_le_exp s])
  have he_sq : (1 + s) ^ 2 * Real.exp (-2 * s) ≤ 1 := by
    have : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this, ← mul_pow]; exact pow_le_one₀ (by positivity) he1
  have h1 := aux_rot_sq c₀ c₁ (s / 8)
  have h2 := aux_rot_sq (t * c₀ + v₀) (t * c₁ + v₁) (s / 8)
  have h3 := aux_blk_shear c₀ c₁ v₀ v₁ s t ht0 hts
  have hfactor : ((Real.exp (-s) * Real.cos (s / 8) * c₀ - Real.exp (-s) * Real.sin (s / 8) * c₁) ^ 2 +
        (Real.exp (-s) * Real.sin (s / 8) * c₀ + Real.exp (-s) * Real.cos (s / 8) * c₁) ^ 2) +
      ((t * (Real.exp (-s) * Real.cos (s / 8)) * c₀ - t * (Real.exp (-s) * Real.sin (s / 8)) * c₁ +
          Real.exp (-s) * Real.cos (s / 8) * v₀ - Real.exp (-s) * Real.sin (s / 8) * v₁) ^ 2 +
       (t * (Real.exp (-s) * Real.sin (s / 8)) * c₀ + t * (Real.exp (-s) * Real.cos (s / 8)) * c₁ +
          Real.exp (-s) * Real.sin (s / 8) * v₀ + Real.exp (-s) * Real.cos (s / 8) * v₁) ^ 2) =
      Real.exp (-2 * s) *
        (((Real.cos (s / 8) * c₀ - Real.sin (s / 8) * c₁) ^ 2 +
          (Real.sin (s / 8) * c₀ + Real.cos (s / 8) * c₁) ^ 2) +
         ((Real.cos (s / 8) * (t * c₀ + v₀) - Real.sin (s / 8) * (t * c₁ + v₁)) ^ 2 +
          (Real.sin (s / 8) * (t * c₀ + v₀) + Real.cos (s / 8) * (t * c₁ + v₁)) ^ 2)) := by
    have : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]; ring
  dsimp only; rw [hfactor, h1, h2]
  calc Real.exp (-2 * s) * (c₀ ^ 2 + c₁ ^ 2 + ((t * c₀ + v₀) ^ 2 + (t * c₁ + v₁) ^ 2))
      ≤ Real.exp (-2 * s) * ((1 + s) ^ 2 * (c₀ ^ 2 + c₁ ^ 2 + v₀ ^ 2 + v₁ ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = ((1 + s) ^ 2 * Real.exp (-2 * s)) * (c₀ ^ 2 + c₁ ^ 2 + v₀ ^ 2 + v₁ ^ 2) := by ring
    _ ≤ 1 * (c₀ ^ 2 + c₁ ^ 2 + v₀ ^ 2 + v₁ ^ 2) :=
        mul_le_mul_of_nonneg_right he_sq (by positivity)
    _ = c₀ ^ 2 + c₁ ^ 2 + v₀ ^ 2 + v₁ ^ 2 := one_mul _

private lemma aux_ab_bound (s a₀ a₁ b₀ b₁ : ℝ) (hs : 0 ≤ s) :
    (Real.exp (-2 * s) * a₀) ^ 2 + (Real.exp (-2 * s) * a₁) ^ 2 +
    (s * Real.exp (-2 * s) * a₀ + Real.exp (-2 * s) * b₀) ^ 2 +
    (s * Real.exp (-2 * s) * a₁ + Real.exp (-2 * s) * b₁) ^ 2 ≤
      a₀ ^ 2 + a₁ ^ 2 + b₀ ^ 2 + b₁ ^ 2 := by
  have he1 : (1 + s) * Real.exp (-s) ≤ 1 := by
    rw [Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos s)).mpr (by linarith [Real.add_one_le_exp s])
  have he_sq : (1 + s) ^ 2 * Real.exp (-2 * s) ≤ 1 := by
    have : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this, ← mul_pow]; exact pow_le_one₀ (by positivity) he1
  have h3 := aux_blk_shear a₀ a₁ b₀ b₁ s s hs le_rfl
  have he4 : Real.exp (-2 * s) ^ 2 ≤ Real.exp (-2 * s) := by
    have : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-2 * s)]
  have hfac : (Real.exp (-2 * s) * a₀) ^ 2 + (Real.exp (-2 * s) * a₁) ^ 2 +
      (s * Real.exp (-2 * s) * a₀ + Real.exp (-2 * s) * b₀) ^ 2 +
      (s * Real.exp (-2 * s) * a₁ + Real.exp (-2 * s) * b₁) ^ 2 =
      Real.exp (-2 * s) ^ 2 * (a₀ ^ 2 + a₁ ^ 2 + ((s * a₀ + b₀) ^ 2 + (s * a₁ + b₁) ^ 2)) := by ring
  rw [hfac]
  calc Real.exp (-2 * s) ^ 2 * (a₀ ^ 2 + a₁ ^ 2 + ((s * a₀ + b₀) ^ 2 + (s * a₁ + b₁) ^ 2))
      ≤ Real.exp (-2 * s) * ((1 + s) ^ 2 * (a₀ ^ 2 + a₁ ^ 2 + b₀ ^ 2 + b₁ ^ 2)) :=
        mul_le_mul he4 h3 (by positivity) (Real.exp_pos _).le
    _ = ((1 + s) ^ 2 * Real.exp (-2 * s)) * (a₀ ^ 2 + a₁ ^ 2 + b₀ ^ 2 + b₁ ^ 2) := by ring
    _ ≤ 1 * (a₀ ^ 2 + a₁ ^ 2 + b₀ ^ 2 + b₁ ^ 2) :=
        mul_le_mul_of_nonneg_right he_sq (by positivity)
    _ = a₀ ^ 2 + a₁ ^ 2 + b₀ ^ 2 + b₁ ^ 2 := one_mul _

/-- Equation (3.4a): `‖exp (s • (B_aux ε + (ε/8) I))‖ ≤ 1` for `0 ≤ ε ≤ 1` and `s ≥ 0`. -/
lemma norm_exp_B_aux_shifted {ε s : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hs : 0 ≤ s) :
    ‖exp (s • (B_aux ε + (ε / 8 : ℝ) • (1 : Mat 14)))‖ ≤ 1 := by
  rw [exp_B_aux_shifted]
  refine rect_l2_opNorm_le_of_sq (Φ_aux ε s) zero_le_one fun w => ?_
  rw [one_mul]
  have h1 := aux_ab_bound s (w.ofLp 2) (w.ofLp 3) (w.ofLp 4) (w.ofLp 5) hs
  have h2 := aux_cs_bound s (w.ofLp 6) (w.ofLp 7) (w.ofLp 8) (w.ofLp 9) s hs hs le_rfl
  have h3 := aux_cs_bound s (w.ofLp 10) (w.ofLp 11) (w.ofLp 12) (w.ofLp 13) (ε * s) hs
    (mul_nonneg hε0 hs) (by nlinarith)
  have hsum_eq : ∑ i : Fin 14, (∑ j : Fin 14, Φ_aux ε s i j * w.ofLp j) ^ 2 =
      ∑ i : Fin 14,
        (let e2 := Real.exp (-2 * s)
         let c := Real.exp (-s) * Real.cos (s / 8)
         let sn := Real.exp (-s) * Real.sin (s / 8)
         match i.val with
         | 0 => w.ofLp 0 | 1 => w.ofLp 1
         | 2 => e2 * w.ofLp 2 | 3 => e2 * w.ofLp 3
         | 4 => s * e2 * w.ofLp 2 + e2 * w.ofLp 4
         | 5 => s * e2 * w.ofLp 3 + e2 * w.ofLp 5
         | 6 => c * w.ofLp 6 - sn * w.ofLp 7
         | 7 => sn * w.ofLp 6 + c * w.ofLp 7
         | 8 => s * c * w.ofLp 6 - s * sn * w.ofLp 7 + c * w.ofLp 8 - sn * w.ofLp 9
         | 9 => s * sn * w.ofLp 6 + s * c * w.ofLp 7 + sn * w.ofLp 8 + c * w.ofLp 9
         | 10 => c * w.ofLp 10 - sn * w.ofLp 11
         | 11 => sn * w.ofLp 10 + c * w.ofLp 11
         | 12 => ε * s * c * w.ofLp 10 - ε * s * sn * w.ofLp 11 + c * w.ofLp 12 - sn * w.ofLp 13
         | 13 => ε * s * sn * w.ofLp 10 + ε * s * c * w.ofLp 11 + sn * w.ofLp 12 + c * w.ofLp 13
         | _ => 0) ^ 2 :=
    Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (Φ_aux_row_sum ε s w i)
  have hsum_14 (f : Fin 14 → ℝ) :
      ∑ i : Fin 14, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
        f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
    have hu : (Finset.univ : Finset (Fin 14)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := by
      decide
    rw [hu]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    ring
  rw [hsum_eq, EuclideanSpace.norm_sq_eq, hsum_14, hsum_14]
  simp only [Real.norm_eq_abs, sq_abs, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 14).val = 3 from rfl, show (4 : Fin 14).val = 4 from rfl,
    show (5 : Fin 14).val = 5 from rfl, show (6 : Fin 14).val = 6 from rfl,
    show (7 : Fin 14).val = 7 from rfl, show (8 : Fin 14).val = 8 from rfl,
    show (9 : Fin 14).val = 9 from rfl, show (10 : Fin 14).val = 10 from rfl,
    show (11 : Fin 14).val = 11 from rfl, show (12 : Fin 14).val = 12 from rfl,
    show (13 : Fin 14).val = 13 from rfl]
  dsimp only at h1 h2 h3 ⊢
  linarith only [h1, h2, h3]

lemma norm_exp_B_aux_le {ε s : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hs : 0 ≤ s) :
    ‖exp (s • B_aux ε)‖ ≤ Real.exp (-ε * s / 8) := by
  rw [exp_B_aux_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (by rw [← exp_B_aux_shifted]; exact norm_exp_B_aux_shifted hε0 hε1 hs)

/-- Equation (3.2): exact 2×2 compression `H_aux * exp (s • B_aux ε) * J_aux`. -/
lemma compressed_eq (ε s : ℝ) :
    H_aux * exp (s • B_aux ε) * J_aux =
      Real.exp (-ε * s / 8) •
        (Matrix.of ![![1 - s * Real.exp (-2 * s), s * Real.exp (-s) * Real.cos (s / 8)],
                     ![ε * s * Real.exp (-s) * Real.cos (s / 8), 1 - s * Real.exp (-2 * s)]] : Mat 2) := by
  rw [exp_B_aux_eq, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [H_aux, Φ_aux, J_aux, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-! ### Auxiliary rate `q_aux ε` (eq. (3.3)) -/

def q_aux_fun (ε s : ℝ) : ℝ :=
  (1 / (ε * s)) * Real.log (1 - s * Real.exp (-2 * s) +
    Real.sqrt ε * s * Real.exp (-s) * |Real.cos (s / 8)|)

def q_aux (ε : ℝ) : ℝ := -(1 / 8) + sSup (q_aux_fun ε '' Set.Ioi 0)

lemma one_sub_s_exp_neg_two_pos {s : ℝ} (hs : 0 < s) : 0 < 1 - s * Real.exp (-2 * s) := by
  have h1 : 2 * s < Real.exp (2 * s) := by linarith [Real.add_one_le_exp (2 * s)]
  have h2 : s < Real.exp (2 * s) := by linarith
  have : s * Real.exp (-2 * s) < 1 := by
    rw [show -2 * s = -(2 * s) by ring, Real.exp_neg]
    exact (mul_inv_lt_iff₀ (Real.exp_pos _)).mpr (by linarith)
  linarith

lemma q_aux_arg_pos {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    0 < 1 - s * Real.exp (-2 * s) + Real.sqrt ε * s * Real.exp (-s) * |Real.cos (s / 8)| := by
  have h1 := one_sub_s_exp_neg_two_pos hs
  have h2 : 0 ≤ Real.sqrt ε * s * Real.exp (-s) * |Real.cos (s / 8)| := by positivity
  linarith

lemma q_aux_fun_le {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) : q_aux_fun ε s ≤ 1 / 4 := by
  unfold q_aux_fun
  have harg := q_aux_arg_pos hε hs
  have hlog : Real.log (1 - s * Real.exp (-2 * s) +
      Real.sqrt ε * s * Real.exp (-s) * |Real.cos (s / 8)|) ≤
      Real.sqrt ε * s * Real.exp (-s) * |Real.cos (s / 8)| - s * Real.exp (-2 * s) := by
    have := Real.log_le_sub_one_of_pos harg
    linarith
  have hr : Real.sqrt ε * s * Real.exp (-s) * |Real.cos (s / 8)| - s * Real.exp (-2 * s) ≤
      ε * s / 4 := by
    have hcos : |Real.cos (s / 8)| ≤ 1 := Real.abs_cos_le_one _
    have h1 : Real.sqrt ε * s * Real.exp (-s) * |Real.cos (s / 8)| ≤
        Real.sqrt ε * s * Real.exp (-s) :=
      mul_le_of_le_one_right (by positivity) hcos
    have hsq : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hsq]
    nlinarith [sq_nonneg (Real.exp (-s) - Real.sqrt ε / 2), Real.sq_sqrt hε.le, hs]
  have hpos : 0 < ε * s := mul_pos hε hs
  calc (1 / (ε * s)) * Real.log _
      ≤ (1 / (ε * s)) * (ε * s / 4) := mul_le_mul_of_nonneg_left (hlog.trans hr) (by positivity)
    _ = 1 / 4 := by field_simp [hpos.ne']

lemma q_aux_bddAbove {ε : ℝ} (hε : 0 < ε) : BddAbove (q_aux_fun ε '' Set.Ioi 0) :=
  ⟨1 / 4, fun _ ⟨_, hs, h⟩ => h ▸ q_aux_fun_le hε hs⟩

lemma q_aux_ge {ε : ℝ} (hε : 0 < ε) : -(1 / 8) ≤ q_aux ε := by
  unfold q_aux
  suffices h : 0 ≤ sSup (q_aux_fun ε '' Set.Ioi 0) by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / Real.sqrt ε)
  let s : ℝ := 8 * ((k : ℝ) + 1) * Real.pi
  have hs_pos : 0 < s := by positivity
  have hs_ge : Real.exp s > 1 / Real.sqrt ε := by
    have : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs_pos
    have h1 : s ≥ (k : ℝ) := by
      have : 3 < Real.pi := Real.pi_gt_three
      simp only [s]; nlinarith
    linarith [Real.add_one_le_exp s]
  have hcos : |Real.cos (s / 8)| = 1 := by
    have : s / 8 = ((k + 1 : ℕ) : ℝ) * Real.pi := by simp only [s]; push_cast; ring
    rw [this, Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow]
  have harg_ge : 1 ≤ 1 - s * Real.exp (-2 * s) +
      Real.sqrt ε * s * Real.exp (-s) * |Real.cos (s / 8)| := by
    rw [hcos, mul_one]
    have hsq : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hlt : Real.exp (-s) < Real.sqrt ε := by
      rw [Real.exp_neg]; exact (inv_lt_comm₀ (Real.exp_pos s) (Real.sqrt_pos.mpr hε)).mpr (by simpa [one_div] using hs_ge)
    rw [hsq]
    have hdiff : 0 < (Real.sqrt ε - Real.exp (-s)) * (s * Real.exp (-s)) :=
      mul_pos (sub_pos.mpr hlt) (mul_pos hs_pos (Real.exp_pos (-s)))
    linarith
  have hq_nn : 0 ≤ q_aux_fun ε s :=
    mul_nonneg (by positivity) (Real.log_nonneg harg_ge)
  exact hq_nn.trans (le_csSup (q_aux_bddAbove hε) ⟨s, hs_pos, rfl⟩)

lemma q_aux_le {ε : ℝ} (hε : 0 < ε) : q_aux ε ≤ 1 / 8 := by
  unfold q_aux
  have hne : (q_aux_fun ε '' Set.Ioi 0).Nonempty := ⟨q_aux_fun ε 1, 1, zero_lt_one, rfl⟩
  have h := csSup_le hne (fun _ ⟨_, hs, h⟩ => h ▸ q_aux_fun_le hε hs)
  linarith

/-- Conjugated 2×2 compression operator norm bound in `|v|_ε = |diag(√ε, 1) v|`. -/
lemma compressed_conj_norm_le {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    let S : Mat 2 := Matrix.of ![![Real.sqrt ε, 0], ![0, 1]]
    let Sinv : Mat 2 := Matrix.of ![![(Real.sqrt ε)⁻¹, 0], ![0, 1]]
    ‖S * (H_aux * exp (s • B_aux ε) * J_aux) * Sinv‖ ≤ Real.exp (q_aux ε * ε * s) := by
  intro S Sinv
  have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  let a := 1 - s * Real.exp (-2 * s)
  let b := Real.sqrt ε * s * Real.exp (-s) * Real.cos (s / 8)
  let M_sym : Mat 2 := Matrix.of ![![a, b], ![b, a]]
  have hmat : S * (H_aux * exp (s • B_aux ε) * J_aux) * Sinv = Real.exp (-ε * s / 8) • M_sym := by
    rw [compressed_eq, Matrix.mul_smul, Matrix.smul_mul]
    congr 1; ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [S, Sinv, M_sym, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        a, b, Fin.isValue, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
    · rw [mul_comm (Real.sqrt ε) _, mul_assoc, mul_inv_cancel₀ hsq.ne', mul_one]
    · ring
    · field_simp [hsq.ne']; rw [Real.sq_sqrt hε.le]; ring
  rw [hmat, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsym_n : ‖M_sym‖ ≤ |a| + |b| := by
    refine rect_l2_opNorm_le_of_sq M_sym (by positivity) fun x => ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, M_sym, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have h1 : (a * x.ofLp 0 + b * x.ofLp 1) ^ 2 + (b * x.ofLp 0 + a * x.ofLp 1) ^ 2 =
        (a ^ 2 + b ^ 2) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) + 4 * a * b * x.ofLp 0 * x.ofLp 1 := by ring
    rw [h1]
    have h2 : 4 * a * b * x.ofLp 0 * x.ofLp 1 ≤ 2 * |a| * |b| * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
      have hab : a * b * x.ofLp 0 * x.ofLp 1 ≤ |a| * |b| * |x.ofLp 0| * |x.ofLp 1| := by
        have := le_abs_self (a * b * x.ofLp 0 * x.ofLp 1)
        simpa [abs_mul, mul_assoc] using this
      have ham : 2 * |x.ofLp 0| * |x.ofLp 1| ≤ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
        nlinarith [sq_nonneg (|x.ofLp 0| - |x.ofLp 1|), sq_abs (x.ofLp 0), sq_abs (x.ofLp 1)]
      have hm := mul_le_mul_of_nonneg_left ham (mul_nonneg (abs_nonneg a) (abs_nonneg b))
      linarith
    have : (|a| + |b|) ^ 2 = a ^ 2 + b ^ 2 + 2 * |a| * |b| := by
      nlinarith [sq_abs a, sq_abs b]
    rw [this]; linarith
  rcases eq_or_lt_of_le hs with rfl | hsp
  · have : ‖M_sym‖ ≤ 1 := hsym_n.trans (by simp [a, b])
    simpa using this
  · have ha_pos : 0 < a := one_sub_s_exp_neg_two_pos hsp
    have hsum_eq : |a| + |b| = 1 - s * Real.exp (-2 * s) +
        Real.sqrt ε * s * Real.exp (-s) * |Real.cos (s / 8)| := by
      rw [abs_of_pos ha_pos]
      change (1 - s * Real.exp (-2 * s)) + |Real.sqrt ε * s * Real.exp (-s) * Real.cos (s / 8)| = _
      congr 1
      simp only [abs_mul, abs_of_pos hsq, abs_of_pos hsp, abs_of_pos (Real.exp_pos _)]
    have hq_le' : q_aux_fun ε s ≤ q_aux ε + 1 / 8 := by
      unfold q_aux; linarith [le_csSup (q_aux_bddAbove hε) ⟨s, hsp, rfl⟩]
    have hlog_le : Real.log (|a| + |b|) ≤ (q_aux ε + 1 / 8) * (ε * s) := by
      rw [hsum_eq]
      have hmul := mul_le_mul_of_nonneg_right hq_le' (mul_pos hε hsp).le
      unfold q_aux_fun at hmul
      have hne : ε * s ≠ 0 := (mul_pos hε hsp).ne'
      rw [show 1 / (ε * s) * Real.log (1 - s * Real.exp (-2 * s) +
          Real.sqrt ε * s * Real.exp (-s) * |Real.cos (s / 8)|) * (ε * s) =
          Real.log (1 - s * Real.exp (-2 * s) +
          Real.sqrt ε * s * Real.exp (-s) * |Real.cos (s / 8)|) by field_simp [hne]] at hmul
      exact hmul
    have hexp_le : |a| + |b| ≤ Real.exp ((q_aux ε + 1 / 8) * (ε * s)) := by
      have := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (by rw [hsum_eq]; exact q_aux_arg_pos hε hsp)] at this
    calc Real.exp (-ε * s / 8) * ‖M_sym‖
        ≤ Real.exp (-ε * s / 8) * (|a| + |b|) :=
          mul_le_mul_of_nonneg_left hsym_n (Real.exp_pos _).le
      _ ≤ Real.exp (-ε * s / 8) * Real.exp ((q_aux ε + 1 / 8) * (ε * s)) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
      _ = Real.exp (q_aux ε * ε * s) := by rw [← Real.exp_add]; congr 1; ring

/-! ### Lemma 3.1: adapted norm `N_ε` on `State 14` -/

/-- Auxiliary discounted flow `D_ε(s) = e^{-q_aux ε * ε * s} * exp (s • B_aux ε)`. -/
private def discAux (ε s : ℝ) : Mat 14 := Real.exp (-q_aux ε * ε * s) • exp (s • B_aux ε)

/-- Finite words of discounted auxiliary flows and the projection `Q_aux`. -/
private inductive AuxProd (ε : ℝ) : Mat 14 → Prop where
  | one : AuxProd ε 1
  | flow {X : Mat 14} (hX : AuxProd ε X) (s : ℝ) (hs : 0 ≤ s) : AuxProd ε (discAux ε s * X)
  | proj {X : Mat 14} (hX : AuxProd ε X) : AuxProd ε (Q_aux * X)

/-- Lemma 3.1 (`oscillations.tex`): for `0 < ε ≤ 1`, there exists a norm `N_ε` on `State 14` with
`‖v‖ ≤ N_ε v ≤ 3 ε^{-1/2} ‖v‖`, `N_ε (Q_aux v) ≤ N_ε v`, and
`N_ε (exp (s • B_aux ε) v) ≤ e^{q_aux ε * ε * s} N_ε v` for all `s ≥ 0`. -/
theorem exists_aux_norm {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : EuclideanSpace ℝ (Fin 14) → ℝ,
      (∀ v, ‖v‖ ≤ N v ∧ N v ≤ 3 * (Real.sqrt ε)⁻¹ * ‖v‖) ∧
      (∀ u v, N (u + v) ≤ N u + N v) ∧
      (∀ (c : ℝ) v, N (c • v) = |c| * N v) ∧
      (∀ v, N (toCLM Q_aux v) ≤ N v) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ v, N (toCLM (exp (s • B_aux ε)) v) ≤ Real.exp (q_aux ε * ε * s) * N v) := by
  have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsq_le1 : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt hε1
  have hinv_ge1 : 1 ≤ (Real.sqrt ε)⁻¹ := one_le_inv₀ hsq |>.mpr hsq_le1
  have hD_le1 : ∀ s : ℝ, 0 ≤ s → ‖discAux ε s‖ ≤ 1 := fun s hs => by
    unfold discAux
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-q_aux ε * ε * s) * ‖exp (s • B_aux ε)‖
        ≤ Real.exp (-q_aux ε * ε * s) * Real.exp (-ε * s / 8) :=
          mul_le_mul_of_nonneg_left (norm_exp_B_aux_le hε0.le hε1 hs) (Real.exp_pos _).le
      _ = Real.exp (-(q_aux ε + 1 / 8) * (ε * s)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [q_aux_ge hε0, mul_nonneg hε0.le hs])
  let S : Mat 2 := ![![Real.sqrt ε, 0], ![0, 1]]
  let Sinv : Mat 2 := ![![(Real.sqrt ε)⁻¹, 0], ![0, 1]]
  have hSSinv : S * Sinv = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [S, Sinv, Matrix.one_apply, mul_inv_cancel₀ hsq.ne']
  have hSinvS : Sinv * S = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [S, Sinv, Matrix.one_apply, inv_mul_cancel₀ hsq.ne']
  have hS_n : ‖S‖ ≤ 1 := by
    refine rect_l2_opNorm_le_of_sq S zero_le_one fun ξ => ?_
    rw [one_mul, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, S,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      mul_pow, zero_mul, add_zero, zero_add, one_mul]
    rw [Real.sq_sqrt hε0.le]; nlinarith [sq_nonneg (ξ.ofLp 0)]
  have hSinv_n : ‖Sinv‖ ≤ (Real.sqrt ε)⁻¹ := by
    refine rect_l2_opNorm_le_of_sq Sinv (by positivity) fun ξ => ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Sinv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      mul_pow, zero_mul, add_zero, zero_add, one_mul]
    have hinv_sq : 1 ≤ ((Real.sqrt ε)⁻¹) ^ 2 := by nlinarith [hinv_ge1]
    nlinarith [sq_nonneg (ξ.ofLp 1), hinv_sq]
  -- Strengthened factorization: every `AuxProd ε X` either has `‖X‖ ≤ 1` or equals
  -- `discAux ε s * J_aux * M * H_aux * S₁` with `s ≥ 0`, `‖S₁‖ ≤ 1`, and `‖S * M * Sinv‖ ≤ 1`.
  have hD_add : ∀ s₁ s₂ : ℝ, discAux ε s₁ * discAux ε s₂ = discAux ε (s₁ + s₂) := fun s₁ s₂ => by
    unfold discAux
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add,
      show -q_aux ε * ε * s₁ + -q_aux ε * ε * s₂ = -q_aux ε * ε * (s₁ + s₂) by ring,
      mat_exp_add_smul]
  have hD_zero : discAux ε 0 = 1 := by
    let := NormedAlgebra.restrictScalars ℚ ℝ (Mat 14)
    simp [discAux, NormedSpace.exp_zero]
  have hform : ∀ X : Mat 14, AuxProd ε X →
      ‖X‖ ≤ 1 ∨ ∃ (s : ℝ) (S₁ : Mat 14) (M : Mat 2),
        0 ≤ s ∧ ‖S₁‖ ≤ 1 ∧ ‖S * M * Sinv‖ ≤ 1 ∧ X = discAux ε s * J_aux * M * H_aux * S₁ := by
    intro X hX
    induction hX with
    | one => exact Or.inl (by simp)
    | @flow X hX t ht ih =>
      rcases ih with h1 | ⟨s, S₁, M, hs, hS₁, hM, rfl⟩
      · exact Or.inl ((Matrix.l2_opNorm_mul _ _).trans
          (by nlinarith [hD_le1 t ht, norm_nonneg (discAux ε t), norm_nonneg X]))
      · right
        refine ⟨t + s, S₁, M, by linarith, hS₁, hM, ?_⟩
        rw [← hD_add t s]; simp only [Matrix.mul_assoc]
    | @proj X hX ih =>
      rcases ih with h1 | ⟨s, S₁, M, hs, hS₁, hM, rfl⟩
      · right
        refine ⟨0, X, 1, le_rfl, h1, by simp [hSSinv], by simp [hD_zero, Q_aux]⟩
      · right
        let K := H_aux * discAux ε s * J_aux
        have hK_n : ‖S * K * Sinv‖ ≤ 1 := by
          have h1' : S * K * Sinv =
              Real.exp (-q_aux ε * ε * s) • (S * (H_aux * exp (s • B_aux ε) * J_aux) * Sinv) := by
            simp [K, discAux, Matrix.mul_smul, Matrix.smul_mul]
          rw [h1', norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          calc Real.exp (-q_aux ε * ε * s) * ‖S * (H_aux * exp (s • B_aux ε) * J_aux) * Sinv‖
              ≤ Real.exp (-q_aux ε * ε * s) * Real.exp (q_aux ε * ε * s) :=
                mul_le_mul_of_nonneg_left (compressed_conj_norm_le hε0 hs) (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        have hKM_n : ‖S * (K * M) * Sinv‖ ≤ 1 := by
          have hfac : S * (K * M) * Sinv = (S * K * Sinv) * (S * M * Sinv) := by
            calc S * (K * M) * Sinv = S * K * 1 * M * Sinv := by simp only [Matrix.mul_assoc, Matrix.mul_one]
              _ = S * K * (Sinv * S) * M * Sinv := by rw [hSinvS]
              _ = (S * K * Sinv) * (S * M * Sinv) := by simp only [Matrix.mul_assoc]
          rw [hfac]
          exact (Matrix.l2_opNorm_mul _ _).trans
            (by nlinarith [norm_nonneg (S * K * Sinv), norm_nonneg (S * M * Sinv)])
        refine ⟨0, S₁, K * M, le_rfl, hS₁, hKM_n, ?_⟩
        rw [hD_zero, Matrix.one_mul]
        simp only [Q_aux, K, Matrix.mul_assoc]
  -- Norm bound `‖X‖ ≤ 3 * (√ε)⁻¹` for every `X` in `AuxProd ε`
  have hAux_bd : ∀ X : Mat 14, AuxProd ε X → ‖X‖ ≤ 3 * (Real.sqrt ε)⁻¹ := fun X hX => by
    rcases hform X hX with h1 | ⟨s, S₁, M, hs, hS₁, hM, rfl⟩
    · linarith
    · have hM_n : ‖M‖ ≤ (Real.sqrt ε)⁻¹ := by
        have hfac : M = Sinv * (S * M * Sinv) * S := by
          calc M = 1 * M * 1 := by simp
            _ = (Sinv * S) * M * (Sinv * S) := by rw [hSinvS]
            _ = Sinv * (S * M * Sinv) * S := by simp only [Matrix.mul_assoc]
        rw [hfac]
        calc ‖Sinv * (S * M * Sinv) * S‖
            ≤ ‖Sinv‖ * ‖S * M * Sinv‖ * ‖S‖ :=
              (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
                (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
          _ ≤ (Real.sqrt ε)⁻¹ * 1 * 1 := by gcongr
          _ = (Real.sqrt ε)⁻¹ := by ring
      calc ‖discAux ε s * J_aux * M * H_aux * S₁‖
          ≤ ‖discAux ε s * J_aux * M * H_aux‖ * ‖S₁‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖discAux ε s * J_aux * M‖ * ‖H_aux‖) * ‖S₁‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ ((‖discAux ε s * J_aux‖ * ‖M‖) * ‖H_aux‖) * ‖S₁‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ (((‖discAux ε s‖ * ‖J_aux‖) * ‖M‖) * ‖H_aux‖) * ‖S₁‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
              (norm_nonneg _)) (norm_nonneg _)
        _ ≤ 1 * Real.sqrt 3 * (Real.sqrt ε)⁻¹ * Real.sqrt 3 * 1 := by
            gcongr
            · exact hD_le1 s hs
            · exact norm_J_aux_le
            · exact norm_H_aux_le
        _ = 3 * (Real.sqrt ε)⁻¹ := by
            have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
            calc 1 * Real.sqrt 3 * (Real.sqrt ε)⁻¹ * Real.sqrt 3 * 1
                = (Real.sqrt 3 * Real.sqrt 3) * (Real.sqrt ε)⁻¹ := by ring
              _ = 3 * (Real.sqrt ε)⁻¹ := by rw [h3]
  let N : EuclideanSpace ℝ (Fin 14) → ℝ := fun v => sSup {r : ℝ | ∃ X, AuxProd ε X ∧ r = ‖toCLM X v‖}
  have hbdd : ∀ v : EuclideanSpace ℝ (Fin 14), BddAbove {r : ℝ | ∃ X, AuxProd ε X ∧ r = ‖toCLM X v‖} := fun v =>
    ⟨3 * (Real.sqrt ε)⁻¹ * ‖v‖, by
      rintro _ ⟨X, hX, rfl⟩
      exact ((toCLM X).le_opNorm v).trans (by
        rw [norm_toCLM]; exact mul_le_mul_of_nonneg_right (hAux_bd X hX) (norm_nonneg v))⟩
  have hne : ∀ v : EuclideanSpace ℝ (Fin 14), {r : ℝ | ∃ X, AuxProd ε X ∧ r = ‖toCLM X v‖}.Nonempty := fun v =>
    ⟨‖v‖, 1, AuxProd.one, by simp [toCLM_one]⟩
  refine ⟨N, fun v => ⟨?_, ?_⟩, fun u v => ?_, fun c v => ?_, fun v => ?_, fun s hs v => ?_⟩
  · exact le_csSup (hbdd v) ⟨1, AuxProd.one, by simp [toCLM_one]⟩
  · exact csSup_le (hne v) fun _ ⟨X, hX, h⟩ => h ▸
      ((toCLM X).le_opNorm v).trans (by
        rw [norm_toCLM]; exact mul_le_mul_of_nonneg_right (hAux_bd X hX) (norm_nonneg v))
  · refine csSup_le (hne (u + v)) ?_
    rintro _ ⟨X, hX, rfl⟩
    calc ‖toCLM X (u + v)‖ = ‖toCLM X u + toCLM X v‖ := by rw [map_add]
      _ ≤ ‖toCLM X u‖ + ‖toCLM X v‖ := norm_add_le _ _
      _ ≤ N u + N v := add_le_add
          (le_csSup (hbdd u) ⟨X, hX, rfl⟩) (le_csSup (hbdd v) ⟨X, hX, rfl⟩)
  · by_cases hc : c = 0
    · subst hc; simp only [zero_smul, abs_zero, zero_mul]
      exact le_antisymm (csSup_le (hne 0) fun _ ⟨_, _, h⟩ => by simp [h])
        (le_csSup (hbdd 0) ⟨1, AuxProd.one, by simp [toCLM_one]⟩)
    · apply le_antisymm
      · refine csSup_le (hne (c • v)) ?_
        rintro _ ⟨X, hX, rfl⟩
        rw [map_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (le_csSup (hbdd v) ⟨X, hX, rfl⟩) (abs_nonneg c)
      · have hpos : 0 < |c| := abs_pos.mpr hc
        rw [← le_div_iff₀' hpos]
        refine csSup_le (hne v) ?_
        rintro _ ⟨X, hX, rfl⟩
        have h1 : |c| * ‖toCLM X v‖ ≤ N (c • v) := by
          have := le_csSup (hbdd (c • v)) ⟨X, hX, rfl⟩
          rwa [map_smul, norm_smul, Real.norm_eq_abs] at this
        exact (le_div_iff₀' hpos).mpr h1
  · refine csSup_le (hne (toCLM Q_aux v)) ?_
    rintro _ ⟨X, hX, rfl⟩
    have hmul : AuxProd ε (X * Q_aux) := by
      clear hbdd hne
      induction hX with
      | one => simpa using AuxProd.proj AuxProd.one
      | flow _ s hs ih => rw [Matrix.mul_assoc]; exact AuxProd.flow ih s hs
      | proj _ ih => rw [Matrix.mul_assoc]; exact AuxProd.proj ih
    exact le_csSup (hbdd v) ⟨X * Q_aux, hmul, by rw [toCLM_mul]; rfl⟩
  · have hmul_d : ∀ X, AuxProd ε X → AuxProd ε (X * discAux ε s) := fun X hX => by
      clear hbdd hne
      induction hX with
      | one => simpa using AuxProd.flow AuxProd.one s hs
      | flow _ t ht ih => rw [Matrix.mul_assoc]; exact AuxProd.flow ih t ht
      | proj _ ih => rw [Matrix.mul_assoc]; exact AuxProd.proj ih
    have hN_disc : N (toCLM (discAux ε s) v) ≤ N v := by
      refine csSup_le (hne _) ?_
      rintro _ ⟨X, hX, rfl⟩
      exact le_csSup (hbdd v) ⟨X * discAux ε s, hmul_d X hX, by rw [toCLM_mul]; rfl⟩
    have heq_v : toCLM (exp (s • B_aux ε)) v = Real.exp (q_aux ε * ε * s) • toCLM (discAux ε s) v := by
      have : exp (s • B_aux ε) = Real.exp (q_aux ε * ε * s) • discAux ε s := by
        simp [discAux, smul_smul, ← Real.exp_add]
      rw [this, toCLM_smul]; rfl
    rw [heq_v]
    have hsmul : N (Real.exp (q_aux ε * ε * s) • toCLM (discAux ε s) v) =
        Real.exp (q_aux ε * ε * s) * N (toCLM (discAux ε s) v) := by
      apply le_antisymm
      · refine csSup_le (hne _) ?_
        rintro _ ⟨X, hX, rfl⟩
        rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (le_csSup (hbdd _) ⟨X, hX, rfl⟩) (Real.exp_pos _).le
      · rw [← le_div_iff₀' (Real.exp_pos _)]
        refine csSup_le (hne _) ?_
        rintro _ ⟨X, hX, rfl⟩
        have h1 : Real.exp (q_aux ε * ε * s) * ‖toCLM X (toCLM (discAux ε s) v)‖ ≤
            N (Real.exp (q_aux ε * ε * s) • toCLM (discAux ε s) v) := by
          have := le_csSup (hbdd (Real.exp (q_aux ε * ε * s) • toCLM (discAux ε s) v))
            ⟨X, hX, rfl⟩
          rwa [map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at this
        exact (le_div_iff₀' (Real.exp_pos _)).mpr h1
    rw [hsmul]
    exact mul_le_mul_of_nonneg_left hN_disc (Real.exp_pos _).le

/-! ### Log-comparison bound (eq. (3.8b)) -/

/-- For `x ≥ 0`, `0 ≤ x - log (1 + x) ≤ x^2 / 2`. -/
lemma sub_log_one_add_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - Real.log (1 + x) ∧ x - Real.log (1 + x) ≤ x ^ 2 / 2 := by
  constructor
  · linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
  · let g : ℝ → ℝ := fun t => t ^ 2 / 2 - (t - Real.log (1 + t))
    have hg_d : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (t ^ 2 / (1 + t)) t := fun t ht => by
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have h2 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
        have ha : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
        have hpos : 1 + t ≠ 0 := by linarith
        simpa [one_div] using ha.log hpos
      exact (h1.sub ((hasDerivAt_id' t).sub h2)).congr_deriv
        (by field_simp [show 1 + t ≠ 0 by linarith]; ring)
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (hg_d t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hg_d t (interior_subset ht)).deriv]
          exact div_nonneg (sq_nonneg t) (by linarith [show 0 ≤ t from interior_subset ht]))
    have := hmono (le_refl 0) hx hx
    simp only [g, zero_pow two_ne_zero, zero_div, add_zero, Real.log_one, sub_zero] at this
    linarith

/-- Equation (3.8b): `|q_aux ε - (-1/8 + profile (log (1/ε) / 16))| ≤ 2 * ε * log (1/ε)`
for all `0 < ε < 1/4`. -/
lemma q_aux_approx_profile {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < 1 / 4) :
    |q_aux ε - (-(1 / 8) + profile (Real.log (1 / ε) / 16))| ≤ 2 * ε * Real.log (1 / ε) := by
  let ℓ : ℝ := Real.log (1 / ε) / 2
  let φ : ℝ := Real.log (1 / ε) / 16
  have hlog_gt : 1 < Real.log (1 / ε) := by
    have h4 : (4 : ℝ) < 1 / ε := by
      rw [one_div]; exact (lt_inv_comm₀ (by norm_num) hε0).mpr (by linarith)
    have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) (he.trans h4)
    rwa [Real.log_exp] at this
  have hℓ_pos : 0 < ℓ := by simp only [ℓ]; linarith
  have he2_ell : Real.exp (-2 * ℓ) = ε := by
    have heq : -2 * ℓ = -Real.log (1 / ε) := by simp only [ℓ]; ring
    rw [heq, Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / ε), one_div, inv_inv]
  have hsq_eq : Real.sqrt ε = Real.exp (-ℓ) := by
    have hsq : ε = Real.exp (-ℓ) * Real.exp (-ℓ) := by
      rw [← Real.exp_add, show -ℓ + -ℓ = -2 * ℓ by ring, he2_ell]
    exact (Real.sqrt_eq_iff_mul_self_eq hε0.le (Real.exp_pos _).le).mpr hsq
  have hrew : ∀ u : ℝ, -ℓ < u → q_aux_fun ε (ℓ + u) =
      Real.log (1 + ε * (ℓ + u) * f_prof φ u) / (ε * (ℓ + u)) := fun u hu => by
    unfold q_aux_fun f_prof
    have harg_eq : 1 - (ℓ + u) * Real.exp (-2 * (ℓ + u)) +
        Real.sqrt ε * (ℓ + u) * Real.exp (-(ℓ + u)) * |Real.cos ((ℓ + u) / 8)| =
        1 + ε * (ℓ + u) * (Real.exp (-u) * |Real.cos (φ + u / 8)| - Real.exp (-2 * u)) := by
      have h1 : Real.exp (-2 * (ℓ + u)) = ε * Real.exp (-2 * u) := by
        rw [← he2_ell, ← Real.exp_add]; congr 1; ring
      have h2 : Real.sqrt ε * Real.exp (-(ℓ + u)) = ε * Real.exp (-u) := by
        rw [hsq_eq, ← Real.exp_add, ← he2_ell, ← Real.exp_add]; congr 1; ring
      have h3 : (ℓ + u) / 8 = φ + u / 8 := by simp only [ℓ, φ]; ring
      rw [h1, show Real.sqrt ε * (ℓ + u) * Real.exp (-(ℓ + u)) =
        (ℓ + u) * (Real.sqrt ε * Real.exp (-(ℓ + u))) by ring, h2, h3]; ring
    rw [harg_eq, one_div, mul_comm, ← div_eq_mul_inv]
  have hneg_u : ∀ u : ℝ, u < 0 → f_prof φ u < 0 := fun u hu => by
    unfold f_prof
    have h1 : |Real.cos (φ + u / 8)| ≤ 1 := Real.abs_cos_le_one _
    have h2 : Real.exp (-u) < Real.exp (-2 * u) := Real.exp_lt_exp.mpr (by linarith)
    have h3 : Real.exp (-u) * |Real.cos (φ + u / 8)| ≤ Real.exp (-u) :=
      mul_le_of_le_one_right (Real.exp_pos _).le h1
    linarith
  have herr_bd : ∀ u : ℝ, 0 ≤ u → 0 < f_prof φ u →
      0 ≤ f_prof φ u - Real.log (1 + ε * (ℓ + u) * f_prof φ u) / (ε * (ℓ + u)) ∧
      f_prof φ u - Real.log (1 + ε * (ℓ + u) * f_prof φ u) / (ε * (ℓ + u)) ≤
        2 * ε * Real.log (1 / ε) := fun u hu hpos => by
    have hs_pos : 0 < ε * (ℓ + u) := mul_pos hε0 (by linarith)
    have ⟨hlo, hhi⟩ := sub_log_one_add_bounds (mul_nonneg hs_pos.le hpos.le)
    have hf_le : f_prof φ u ≤ Real.exp (-u) := f_prof_le_exp φ u
    have hdiv_lo : 0 ≤ f_prof φ u - Real.log (1 + ε * (ℓ + u) * f_prof φ u) / (ε * (ℓ + u)) := by
      rw [show f_prof φ u - Real.log (1 + ε * (ℓ + u) * f_prof φ u) / (ε * (ℓ + u)) =
          (ε * (ℓ + u) * f_prof φ u - Real.log (1 + ε * (ℓ + u) * f_prof φ u)) / (ε * (ℓ + u)) by
            field_simp [hs_pos.ne']]
      exact div_nonneg hlo hs_pos.le
    have hdiv_hi : f_prof φ u - Real.log (1 + ε * (ℓ + u) * f_prof φ u) / (ε * (ℓ + u)) ≤
        ε * (ℓ + u) * Real.exp (-2 * u) / 2 := by
      rw [show f_prof φ u - Real.log (1 + ε * (ℓ + u) * f_prof φ u) / (ε * (ℓ + u)) =
          (ε * (ℓ + u) * f_prof φ u - Real.log (1 + ε * (ℓ + u) * f_prof φ u)) / (ε * (ℓ + u)) by
            field_simp [hs_pos.ne'], div_le_iff₀ hs_pos]
      have hsq : Real.exp (-2 * u) = Real.exp (-u) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hf2 : f_prof φ u ^ 2 ≤ Real.exp (-2 * u) := by
        rw [hsq]; nlinarith
      calc ε * (ℓ + u) * f_prof φ u - Real.log (1 + ε * (ℓ + u) * f_prof φ u)
          ≤ (ε * (ℓ + u) * f_prof φ u) ^ 2 / 2 := hhi
        _ = (ε * (ℓ + u)) ^ 2 * f_prof φ u ^ 2 / 2 := by ring
        _ ≤ (ε * (ℓ + u)) ^ 2 * Real.exp (-2 * u) / 2 := by gcongr
        _ = ε * (ℓ + u) * Real.exp (-2 * u) / 2 * (ε * (ℓ + u)) := by ring
    have htail : (ℓ + u) * Real.exp (-2 * u) ≤ ℓ + 1 := by
      have he1 : Real.exp (-2 * u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have heu : u * Real.exp (-2 * u) ≤ 1 := by
        have : 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
        have h' : 2 * u * Real.exp (-2 * u) ≤ 1 := by
          rw [show -2 * u = -(2 * u) by ring, Real.exp_neg]
          exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
        linarith
      nlinarith
    refine ⟨hdiv_lo, hdiv_hi.trans ?_⟩
    simp only [ℓ] at htail ⊢
    nlinarith
  have heq_sub : q_aux ε - (-(1 / 8) + profile φ) = sSup (q_aux_fun ε '' Set.Ioi 0) - profile φ := by
    unfold q_aux; ring
  rw [heq_sub]
  have hprof_pos : 0 < profile φ := profile_pos φ
  -- Upper bound: `sSup (q_aux_fun ε '' Ioi 0) ≤ profile φ`
  have hup : sSup (q_aux_fun ε '' Set.Ioi 0) ≤ profile φ := by
    refine csSup_le ⟨q_aux_fun ε 1, 1, zero_lt_one, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    let u := s - ℓ
    have hs_eq : s = ℓ + u := by simp only [u]; ring
    have hu_gt : -ℓ < u := by change 0 < s at hs; linarith
    rw [hs_eq, hrew u hu_gt]
    by_cases hf : 0 < f_prof φ u
    · have hu_nn : 0 ≤ u := by by_contra h; push Not at h; linarith [hneg_u u h]
      have h1 := (herr_bd u hu_nn hf).1
      have h2 : f_prof φ u ≤ profile φ := (profile_isGreatest φ).2 ⟨u, hu_nn, rfl⟩
      linarith
    · push Not at hf
      have hs_pos : 0 < ε * (ℓ + u) := mul_pos hε0 (by linarith)
      have hlog_le0 : Real.log (1 + ε * (ℓ + u) * f_prof φ u) ≤ 0 := by
        have harg_pos : 0 < 1 + ε * (ℓ + u) * f_prof φ u := by
          have := q_aux_arg_pos hε0 hs
          have h1 : Real.exp (-2 * (ℓ + u)) = ε * Real.exp (-2 * u) := by
            rw [← he2_ell, ← Real.exp_add]; congr 1; ring
          have h2 : Real.sqrt ε * Real.exp (-(ℓ + u)) = ε * Real.exp (-u) := by
            rw [hsq_eq, ← Real.exp_add, ← he2_ell, ← Real.exp_add]; congr 1; ring
          have h3 : (ℓ + u) / 8 = φ + u / 8 := by simp only [ℓ, φ]; ring
          have heq' : 1 + ε * (ℓ + u) * f_prof φ u =
              1 - (ℓ + u) * Real.exp (-2 * (ℓ + u)) +
                Real.sqrt ε * (ℓ + u) * Real.exp (-(ℓ + u)) * |Real.cos ((ℓ + u) / 8)| := by
            unfold f_prof
            rw [h1, show Real.sqrt ε * (ℓ + u) * Real.exp (-(ℓ + u)) =
              (ℓ + u) * (Real.sqrt ε * Real.exp (-(ℓ + u))) by ring, h2, h3]; ring
          rw [heq', ← hs_eq]; exact this
        have := Real.log_le_sub_one_of_pos harg_pos
        nlinarith
      exact (div_nonpos_of_nonpos_of_nonneg hlog_le0 hs_pos.le).trans hprof_pos.le
  -- Lower bound: `profile φ - 2 * ε * log (1 / ε) ≤ sSup (q_aux_fun ε '' Ioi 0)`
  have hlo : profile φ - 2 * ε * Real.log (1 / ε) ≤ sSup (q_aux_fun ε '' Set.Ioi 0) := by
    obtain ⟨u, hu, heq_u⟩ := (profile_isGreatest φ).1
    change 0 ≤ u at hu
    change f_prof φ u = profile φ at heq_u
    have hf_pos : 0 < f_prof φ u := heq_u.symm ▸ hprof_pos
    have h1 := (herr_bd u hu hf_pos).2
    have hmem : q_aux_fun ε (ℓ + u) ∈ q_aux_fun ε '' Set.Ioi 0 :=
      ⟨ℓ + u, Set.mem_Ioi.mpr (by linarith only [hℓ_pos, hu]), rfl⟩
    have hle := le_csSup (q_aux_bddAbove hε0) hmem
    rw [hrew u (by linarith only [hℓ_pos, hu])] at hle
    linarith only [h1, hle, heq_u]
  have herr_nn : 0 ≤ 2 * ε * Real.log (1 / ε) := by nlinarith only [hε0, hlog_gt]
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hup, herr_nn]⟩

end ImpulsiveProof

module
public import Impulsive.Rates
public import DAE.Spectral
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.Projection

/-!
# Discrete Berger-Wang (bounded-radius form) and Lemma 2.1

Adapted with provenance from Haibo Lu's Palomar 000283 v1 (`SwitchedDAE`, Apache-2.0):
the maximal invariant flag construction (`DAE/Existence.lean`), Fitting-decomposition
nilpotency (`DAE/Radical.lean`), trace-radical vanishing on irreducible quotients
(`DAE/Orbit.lean`, `DAE/TraceBound.lean`), and triangular polynomial growth bound
(`DAE/Triangular.lean`) are generalized here from `SwitchedDAE.Modes` to arbitrary
bounded sets `𝒫` of endomorphisms on a finite-dimensional real normed space `E`.

Using those ingredients we prove:
- `discrete_berger_wang_scaled`: if `𝒫 ⊆ Op E` is bounded and every nonempty finite
  product has Gelfand radius `≤ 1`, then for any `0 < η < 1` the scaled products
  `(w.map (η • ·)).prod` are uniformly bounded.
- `lemma_norm` (Lemma 2.1 of the manuscript): constructs a norm `N` on `E` satisfying
  `N (Y x) ≤ exp (b * t) * N x` for all `(Y, t) ∈ 𝒯` whenever `b > b₀`.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
open scoped ENNReal

namespace ImpulsiveProof

/-! ### Algebraic invariant flags and trace-based boundedness (adapted from Palomar 000283 v1) -/

section AlgFlag
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Invariance of a submodule under a real subalgebra of continuous endomorphisms. -/
def AlgInv (𝒜 : Subalgebra ℝ (E →L[ℝ] E)) (U : Submodule ℝ E) : Prop :=
  ∀ X ∈ 𝒜, ∀ x ∈ U, X x ∈ U

/-- A maximal invariant flag for a subalgebra `𝒜` on `E`. -/
structure AlgFlag (𝒜 : Subalgebra ℝ (E →L[ℝ] E)) where
  r : ℕ
  V : ℕ → Submodule ℝ E
  first : V 0 = ⊥
  last : V r = ⊤
  strict : ∀ i < r, V i < V (i + 1)
  invariant : ∀ i ≤ r, AlgInv 𝒜 (V i)
  irreducible : ∀ i < r, ∀ W, AlgInv 𝒜 W → V i ≤ W → W ≤ V (i + 1) →
    W = V i ∨ W = V (i + 1)

/-- Grow a maximal `𝒜`-invariant flag above any invariant subspace `U`.
Adapted from `SwitchedDAE.chain_above` (Palomar 000283 v1, Apache-2.0). -/
lemma exists_alg_chain_above (𝒜 : Subalgebra ℝ (E →L[ℝ] E)) (U : Submodule ℝ E)
    (hU : AlgInv 𝒜 U) :
    ∃ r : ℕ, ∃ V : ℕ → Submodule ℝ E,
      V 0 = U ∧ V r = ⊤ ∧ (∀ i < r, V i < V (i + 1)) ∧
      (∀ i ≤ r, AlgInv 𝒜 (V i)) ∧
      (∀ i < r, ∀ W, AlgInv 𝒜 W → V i ≤ W → W ≤ V (i + 1) →
        W = V i ∨ W = V (i + 1)) := by
  induction U using (wellFounded_gt (α := Submodule ℝ E)).induction with
  | h U ih =>
    by_cases he : U = ⊤
    · exact ⟨0, fun _ => U, rfl, he, fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ _ => hU, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    have ht : AlgInv 𝒜 ⊤ := fun _ _ _ _ => trivial
    obtain ⟨V, ⟨hlt, hV⟩, hmin⟩ := wellFounded_lt.has_min
      {W | U < W ∧ AlgInv 𝒜 W} ⟨⊤, lt_top_iff_ne_top.mpr he, ht⟩
    obtain ⟨r, B, h₀, h₁, hs, hinv, hirr⟩ := ih V hlt hV
    let C : ℕ → Submodule ℝ E := fun n => Nat.casesOn n U B
    refine ⟨r + 1, C, rfl, h₁, ?_, ?_, ?_⟩
    · rintro (_ | i) hi
      · exact show U < B 0 from h₀.symm ▸ hlt
      · exact hs i (Nat.lt_of_succ_lt_succ hi)
    · rintro (_ | i) hi
      · exact hU
      · exact hinv i (Nat.le_of_succ_le_succ hi)
    · rintro (_ | i) hi
      · change ∀ W, AlgInv 𝒜 W → U ≤ W → W ≤ B 0 → W = U ∨ W = B 0
        rw [h₀]
        intro W hw hu hwv
        exact or_iff_not_imp_left.mpr fun hn =>
          hwv.eq_of_not_lt (hmin W ⟨lt_of_le_of_ne hu (Ne.symm hn), hw⟩)
      · exact hirr i (Nat.lt_of_succ_lt_succ hi)

lemma exists_alg_flag (𝒜 : Subalgebra ℝ (E →L[ℝ] E)) : Nonempty (AlgFlag 𝒜) := by
  obtain ⟨r, V, h₀, h₁, hs, hinv, hirr⟩ :=
    exists_alg_chain_above 𝒜 ⊥ (fun X _ x hx => by
      have hx0 : x = 0 := hx
      simp [hx0])
  exact ⟨⟨r, V, h₀, h₁, hs, hinv, hirr⟩⟩

/-- Fitting decomposition yields nilpotency when a left ideal contains no nonzero idempotent.
Adapted from `SwitchedDAE.nilpotent_of_no_idempotent` (Palomar 000283 v1, Apache-2.0). -/
lemma alg_nilpotent_of_no_idempotent {R : Type} [Ring R] [Algebra ℝ R]
    [FiniteDimensional ℝ R] (z : R)
    (h : ∀ e : R, e * e = e → (∃ b, e = b * z) → e = 0) : IsNilpotent z := by
  let L := LinearMap.mulRight ℝ z
  have pow_eq (n : ℕ) (b : R) : (L ^ n) b = b * z ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ, ← mul_assoc]
      rfl
  obtain ⟨n, hc, hn⟩ :=
    (L.eventually_isCompl_ker_pow_range_pow.and (eventually_gt_atTop 0)).exists
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp
    (show (1 : R) ∈ LinearMap.ker (L ^ n) ⊔ LinearMap.range (L ^ n) by
      rw [hc.sup_eq_top]; trivial)
  rw [LinearMap.mem_ker, pow_eq] at hx
  obtain ⟨b, hb⟩ := hy
  rw [pow_eq] at hb
  have hxy : x * y = 0 := by
    refine Submodule.disjoint_def.mp hc.disjoint _ ?_ ?_
    · rw [LinearMap.mem_ker, pow_eq, show x * y = x - x * x by
          calc x * y = x * (x + y) - x * x := by rw [mul_add, add_sub_cancel_left]
               _ = _ := by rw [he, mul_one]]
      rw [sub_mul, mul_assoc, hx, mul_zero, sub_zero]
    · rw [← hb, ← mul_assoc]
      exact ⟨x * b, pow_eq n (x * b)⟩
  have hyy : y * y = y := by
    calc y * y = (x + y) * y - x * y := by rw [add_mul, add_sub_cancel_left]
         _ = y := by rw [he, one_mul, hxy, sub_zero]
  have hy0 : y = 0 := h y hyy ⟨b * z ^ (n - 1), by
    rw [← hb, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]⟩
  refine ⟨n, ?_⟩
  rw [hy0, add_zero] at he
  rwa [he, one_mul] at hx

/-- Trace radical vanishes on every irreducible factor of an `AlgFlag`.
Adapted from `SwitchedDAE.Flag.trace_kernel` (Palomar 000283 v1, Apache-2.0). -/
lemma AlgFlag.trace_kernel {𝒜 : Subalgebra ℝ (E →L[ℝ] E)} (F : AlgFlag 𝒜)
    (i : Fin F.r) {Z : E →L[ℝ] E} (hZ : Z ∈ 𝒜)
    (htr : ∀ Y ∈ 𝒜, SwitchedDAE.tr E (Y * Z) = 0)
    {x : E} (hx : x ∈ F.V (i.val + 1)) :
    Z x ∈ F.V i := by
  by_contra hnot
  have hnil : ∀ Y : 𝒜, IsNilpotent (Y.val * Z) := by
    intro Y
    let z : 𝒜 := Y * ⟨Z, hZ⟩
    have hz : IsNilpotent z := by
      refine alg_nilpotent_of_no_idempotent (R := 𝒜) z fun e he ⟨b, hb⟩ => ?_
      have he_val : e.val * e.val = e.val := congrArg Subtype.val he
      have htr_e : SwitchedDAE.tr E e.val = 0 := by
        have : e.val = (b.val * Y.val) * Z := by
          have := congrArg Subtype.val hb
          simpa [z, mul_assoc] using this
        rw [this]
        exact htr (b.val * Y.val) (𝒜.mul_mem b.property Y.property)
      exact Subtype.ext (SwitchedDAE.idempotent_trace_zero he_val htr_e)
    obtain ⟨k, hk⟩ := hz
    exact ⟨k, by simpa [z] using congrArg Subtype.val hk⟩
  let W : Submodule ℝ E := F.V i ⊔ Submodule.span ℝ {w | ∃ Y ∈ 𝒜, w = Y (Z x)}
  have hW_inv : AlgInv 𝒜 W := by
    intro A hA w hw
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
    refine Submodule.mem_sup.mpr ⟨A u, F.invariant i.val i.isLt.le A hA u hu, A v, ?_, (map_add A u v).symm⟩
    clear hw u hu
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨Y, hY, rfl⟩ := hy
      exact Submodule.subset_span ⟨A * Y, 𝒜.mul_mem hA hY, rfl⟩
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c y _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
  have hW_le : W ≤ F.V (i.val + 1) := by
    refine sup_le (F.strict i.val i.isLt).le ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨Y, hY, rfl⟩
    exact F.invariant (i.val + 1) i.isLt Y hY (Z x) (F.invariant (i.val + 1) i.isLt Z hZ x hx)
  have hW_ne : W ≠ F.V i := by
    intro heq
    have hmem : Z x ∈ W := Submodule.mem_sup_right (Submodule.subset_span ⟨1, 𝒜.one_mem, by simp⟩)
    rw [heq] at hmem
    exact hnot hmem
  have hW_eq : W = F.V (i.val + 1) :=
    (F.irreducible i.val i.isLt W hW_inv le_sup_left hW_le).resolve_left hW_ne
  have hxW : x ∈ W := hW_eq.symm ▸ hx
  rcases Submodule.mem_sup.mp hxW with ⟨u, hu, v, hv, hsum⟩
  have hspan_eq : Submodule.span ℝ {w | ∃ Y ∈ 𝒜, w = Y (Z x)} =
      {w | ∃ Y ∈ 𝒜, w = Y (Z x)} := by
    let O : Submodule ℝ E :=
      { carrier := {w | ∃ Y ∈ 𝒜, w = Y (Z x)}
        add_mem' := by
          rintro _ _ ⟨Y₁, hY₁, rfl⟩ ⟨Y₂, hY₂, rfl⟩
          exact ⟨Y₁ + Y₂, 𝒜.add_mem hY₁ hY₂, rfl⟩
        zero_mem' := ⟨0, 𝒜.zero_mem, rfl⟩
        smul_mem' := by
          rintro c _ ⟨Y, hY, rfl⟩
          exact ⟨c • Y, 𝒜.smul_mem hY c, rfl⟩ }
    change (Submodule.span ℝ (O : Set E) : Set E) = (O : Set E)
    rw [Submodule.span_eq]
  have hv_mem : v ∈ {w | ∃ Y ∈ 𝒜, w = Y (Z x)} := by
    rw [← hspan_eq]; exact hv
  obtain ⟨Y, hY, rfl⟩ := hv_mem
  have hstep : ∀ k : ℕ, x - ((Y * Z) ^ k) x ∈ F.V i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : x - (Y * Z) x ∈ F.V i := by
        have : x - (Y * Z) x = u := by
          rw [mul_apply_eq_comp]
          conv_lhs => arg 1; rw [← hsum]
          exact add_sub_cancel_right u (Y (Z x))
        rwa [this]
      have h2 : (Y * Z) (x - ((Y * Z) ^ k) x) ∈ F.V i :=
        F.invariant i.val i.isLt.le (Y * Z) (𝒜.mul_mem hY hZ) _ ih
      have : x - ((Y * Z) ^ (k + 1)) x =
          (x - (Y * Z) x) + (Y * Z) (x - ((Y * Z) ^ k) x) := by
        rw [pow_succ', mul_apply_eq_comp, map_sub]
        abel
      rw [this]
      exact (F.V i).add_mem h1 h2
  obtain ⟨k, hk⟩ := hnil ⟨Y, hY⟩
  have hfin := hstep k
  rw [hk] at hfin
  have hx_mem : x ∈ F.V i := by simpa using hfin
  exact hnot (F.invariant i.val i.isLt.le Z hZ x hx_mem)

end AlgFlag

section AlgFlagProofs
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Direct-sum complement of `F.V i`, with projection vanishing on `F.V i`. -/
def AlgFlag.compProj {𝒜 : Subalgebra ℝ (E →L[ℝ] E)} (F : AlgFlag 𝒜) (i : Fin F.r) : E →L[ℝ] E :=
  let hC := (Submodule.exists_isCompl (F.V i)).choose_spec
  let W := (Submodule.exists_isCompl (F.V i)).choose
  (W.subtype.comp (Submodule.projectionOnto W (F.V i) hC.symm)).toContinuousLinearMap

lemma AlgFlag.compProj_ker {𝒜 : Subalgebra ℝ (E →L[ℝ] E)} (F : AlgFlag 𝒜) (i : Fin F.r)
    {x : E} (hx : x ∈ F.V i) : F.compProj i x = 0 := by
  simp only [AlgFlag.compProj, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    Submodule.coe_subtype]
  have h := Submodule.projectionOnto_apply_right
    (Submodule.exists_isCompl (F.V i)).choose_spec.symm ⟨x, hx⟩
  simp [h]

lemma AlgFlag.compProj_diff {𝒜 : Subalgebra ℝ (E →L[ℝ] E)} (F : AlgFlag 𝒜) (i : Fin F.r)
    {x : E} : x - F.compProj i x ∈ F.V i := by
  let hC := (Submodule.exists_isCompl (F.V i)).choose_spec
  let W := (Submodule.exists_isCompl (F.V i)).choose
  have hx : x ∈ F.V i ⊔ W := by rw [hC.sup_eq_top]; trivial
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  have h1 : F.compProj i u = 0 := by
    simp only [AlgFlag.compProj, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      Submodule.coe_subtype]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_right hC.symm ⟨u, hu⟩)
  have h2 : F.compProj i w = w := by
    simp only [AlgFlag.compProj, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      Submodule.coe_subtype]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hC.symm ⟨w, hw⟩)
  rw [map_add, h1, h2, zero_add, add_sub_cancel_right]
  exact hu

lemma AlgFlag.compProj_mem_succ {𝒜 : Subalgebra ℝ (E →L[ℝ] E)} (F : AlgFlag 𝒜) (i : Fin F.r)
    {x : E} (hx : x ∈ F.V (i.val + 1)) : F.compProj i x ∈ F.V (i.val + 1) := by
  have hd : F.compProj i x = x - (x - F.compProj i x) := by abel
  rw [hd]
  exact (F.V (i.val + 1)).sub_mem hx ((F.strict i.val i.isLt).le (F.compProj_diff i))

lemma AlgFlag.trace_control_on {𝒜 : Subalgebra ℝ (E →L[ℝ] E)} (F : AlgFlag 𝒜)
    (i : Fin F.r) {s : Finset (E →L[ℝ] E)}
    (hs_span : Submodule.span ℝ (↑s : Set (E →L[ℝ] E)) = 𝒜.toSubmodule) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Z ∈ 𝒜, ∀ x ∈ F.V (i.val + 1),
      ‖F.compProj i (Z x)‖ ≤ K * (∑ Y ∈ s, |SwitchedDAE.tr E (Y * Z)|) * ‖x‖ := by
  let T : 𝒜 →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun x Y => SwitchedDAE.tr E (Y.val * x.val)
      map_add' := fun x y => by ext Y; simp [mul_add]
      map_smul' := fun r x => by ext Y; simp }
  obtain ⟨g, hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let S := g.toContinuousLinearMap
  refine ⟨‖F.compProj i‖ * ‖S‖, by positivity, fun Z hZ x hx => ?_⟩
  let xz : 𝒜 := ⟨Z, hZ⟩
  let y : 𝒜 := g (T.rangeRestrict xz)
  have hTeq : T y = T xz := congrArg Subtype.val (DFunLike.congr_fun hg (T.rangeRestrict xz))
  have htr0 : ∀ Y ∈ 𝒜, SwitchedDAE.tr E (Y * (xz.val - y.val)) = 0 := by
    intro Y hY
    change Y ∈ 𝒜.toSubmodule at hY
    rw [← hs_span] at hY
    induction hY using Submodule.span_induction with
    | mem Y' hY' =>
      have := congrFun hTeq ⟨Y', hY'⟩
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [mul_sub, map_sub, this, sub_self]
    | zero => simp
    | add Y₁ Y₂ _ _ ih₁ ih₂ => simp [add_mul, ih₁, ih₂]
    | smul c Y₁ _ ih => simp [ih]
  have hmem : (Z - y.val) x ∈ F.V i :=
    F.trace_kernel i (𝒜.sub_mem hZ y.property) htr0 hx
  have hker : F.compProj i (Z x) = F.compProj i (y.val x) := by
    have := F.compProj_ker i hmem
    simp only [sub_apply, map_sub, sub_eq_zero] at this
    exact this
  have hnorm_T : ‖T.rangeRestrict xz‖ ≤ ∑ Y ∈ s, |SwitchedDAE.tr E (Y * Z)| := by
    change ‖T xz‖ ≤ _
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun Y => ?_
    change |SwitchedDAE.tr E (Y.val * Z)| ≤ _
    exact Finset.single_le_sum (f := fun Y' => |SwitchedDAE.tr E (Y' * Z)|)
      (fun Y' _ => abs_nonneg _) Y.property
  rw [hker]
  calc ‖F.compProj i (y.val x)‖
      ≤ ‖F.compProj i‖ * ‖y.val x‖ := (F.compProj i).le_opNorm _
    _ ≤ ‖F.compProj i‖ * (‖y.val‖ * ‖x‖) := by gcongr; exact y.val.le_opNorm x
    _ = ‖F.compProj i‖ * ‖y‖ * ‖x‖ := by change _ = ‖F.compProj i‖ * ‖y.val‖ * ‖x‖; ring
    _ ≤ ‖F.compProj i‖ * (‖S‖ * ‖T.rangeRestrict xz‖) * ‖x‖ := by
        gcongr; exact S.le_opNorm (T.rangeRestrict xz)
    _ ≤ ‖F.compProj i‖ * (‖S‖ * (∑ Y ∈ s, |SwitchedDAE.tr E (Y * Z)|)) * ‖x‖ := by gcongr
    _ = (‖F.compProj i‖ * ‖S‖) * (∑ Y ∈ s, |SwitchedDAE.tr E (Y * Z)|) * ‖x‖ := by ring

/-- Polynomial growth along an `AlgFlag` when single factors have norm `≤ H` and
all finite products have diagonal projections bounded by `K`.
Adapted from `SwitchedDAE.Flag.level_bound` (Palomar 000283 v1, Apache-2.0). -/
lemma AlgFlag.level_bound {𝒜 : Subalgebra ℝ (E →L[ℝ] E)} (F : AlgFlag 𝒜)
    {S : Set (E →L[ℝ] E)} {K H : ℝ} (hK1 : 1 ≤ K) (hH1 : 1 ≤ H)
    (hsub : S ⊆ 𝒜) (hH : ∀ M ∈ S, ‖M‖ ≤ H)
    (hdiag : ∀ l : List (E →L[ℝ] E), (∀ M ∈ l, M ∈ S) →
      ∀ i : Fin F.r, ∀ x ∈ F.V (i.val + 1), ‖F.compProj i (l.prod x)‖ ≤ K * ‖x‖)
    (j : ℕ) (hj : j < F.r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ l : List (E →L[ℝ] E), (∀ M ∈ l, M ∈ S) →
      ∀ x ∈ F.V (j + 1), ‖l.prod x‖ ≤ C * (1 + (l.length : ℝ)) ^ j * ‖x‖ := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hH0 : 0 ≤ H := zero_le_one.trans hH1
  have hprod_inv : ∀ l : List (E →L[ℝ] E), (∀ M ∈ l, M ∈ S) → l.prod ∈ 𝒜 := by
    intro l hl
    induction l with
    | nil => exact 𝒜.one_mem
    | cons M l ih =>
      exact 𝒜.mul_mem (hsub (hl M List.mem_cons_self))
        (ih fun M' hM' => hl M' (List.mem_cons_of_mem _ hM'))
  induction j with
  | zero =>
    refine ⟨K, hK1, fun l hl x hx => ?_⟩
    let i : Fin F.r := ⟨0, hj⟩
    have hd : l.prod x - F.compProj i (l.prod x) ∈ F.V 0 := F.compProj_diff i
    rw [F.first, Submodule.mem_bot, sub_eq_zero] at hd
    rw [hd, pow_zero, mul_one]
    exact hdiag l hl i x hx
  | succ j ih =>
    obtain ⟨C, hC1, hlow⟩ := ih (by omega)
    have hC0 : 0 ≤ C := zero_le_one.trans hC1
    let i : Fin F.r := ⟨j + 1, hj⟩
    have hproj : ∀ l : List (E →L[ℝ] E), (∀ M ∈ l, M ∈ S) →
        ∀ l₀ : List (E →L[ℝ] E), (∀ M ∈ l₀, M ∈ S) →
        ∀ x ∈ F.V (i.val + 1),
        ‖l.prod (F.compProj i (l₀.prod x))‖ ≤
          (K + (l.length : ℝ) * (C * (1 + (l.length : ℝ)) ^ j * (H * K + K))) * ‖x‖ := by
      intro l hl l₀ hl₀ x hx
      induction l using List.reverseRecOn generalizing l₀ with
      | nil => simpa using hdiag l₀ hl₀ i x hx
      | append_singleton l M ih_l =>
        obtain ⟨hl', hM'⟩ := List.forall_mem_append.mp hl
        have hM_mem : M ∈ S := hM' M List.mem_cons_self
        have hprod_l₀ : l₀.prod x ∈ F.V (i.val + 1) :=
          F.invariant (i.val + 1) i.isLt _ (hprod_inv l₀ hl₀) x hx
        let z := M (F.compProj i (l₀.prod x)) - F.compProj i ((M * l₀.prod) x)
        have hz_mem : z ∈ F.V i.val := by
          have h1 := F.compProj_diff i (x := l₀.prod x)
          have h2 := F.compProj_diff i (x := M (l₀.prod x))
          have h1' : M (l₀.prod x - F.compProj i (l₀.prod x)) ∈ F.V i.val :=
            F.invariant i.val i.isLt.le M (hsub hM_mem) _ h1
          have := (F.V i.val).sub_mem h2 h1'
          rw [map_sub] at this
          simpa [z, sub_sub_sub_cancel_left] using this
        have hzn : ‖z‖ ≤ (H * K + K) * ‖x‖ := by
          rw [add_mul, mul_assoc]
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · calc ‖M (F.compProj i (l₀.prod x))‖
                ≤ ‖M‖ * ‖F.compProj i (l₀.prod x)‖ := M.le_opNorm _
              _ ≤ H * (K * ‖x‖) := mul_le_mul (hH M hM_mem) (hdiag l₀ hl₀ i x hx)
                  (norm_nonneg _) hH0
          · simpa [List.prod_cons] using hdiag (M :: l₀) (by
              intro M₁ hM₁
              rcases List.mem_cons.mp hM₁ with rfl | hM₁
              · exact hM_mem
              · exact hl₀ M₁ hM₁) i x hx
        have hdz := (hlow l hl' z hz_mem).trans (mul_le_mul_of_nonneg_left hzn (by positivity))
        have hrec := ih_l hl' (M :: l₀) (by
          intro M₁ hM₁
          rcases List.mem_cons.mp hM₁ with rfl | hM₁
          · exact hM_mem
          · exact hl₀ M₁ hM₁)
        rw [List.prod_append, List.prod_singleton, mul_apply_eq_comp,
          show M (F.compProj i (l₀.prod x)) = z + F.compProj i ((M * l₀.prod) x) from
            (sub_add_cancel _ _).symm,
          map_add, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        calc ‖l.prod z + l.prod (F.compProj i ((M * l₀.prod) x))‖
            ≤ ‖l.prod z‖ + ‖l.prod (F.compProj i ((M * l₀.prod) x))‖ := norm_add_le _ _
          _ ≤ (K + ((l.length : ℝ) + 1) * (C * (1 + (l.length : ℝ)) ^ j * (H * K + K))) * ‖x‖ := by
              have hrec' : ‖l.prod (F.compProj i ((M * l₀.prod) x))‖ ≤
                  (K + (l.length : ℝ) * (C * (1 + (l.length : ℝ)) ^ j * (H * K + K))) * ‖x‖ := by
                simpa [List.prod_cons] using hrec
              linarith
          _ ≤ (K + ((l.length : ℝ) + 1) * (C * (1 + ((l.length : ℝ) + 1)) ^ j * (H * K + K))) * ‖x‖ := by
              gcongr; linarith
    refine ⟨K + C * (1 + K) + C * (H * K + K), by nlinarith [mul_nonneg hC0 hK0, mul_nonneg hH0 hK0],
      fun l hl x hx => ?_⟩
    have hsplit : l.prod x = l.prod (x - F.compProj i x) + l.prod (F.compProj i x) := by
      rw [← map_add, sub_add_cancel]
    have hdiff_n : ‖x - F.compProj i x‖ ≤ (1 + K) * ‖x‖ := by
      rw [add_mul, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (by simpa using hdiag [] (by simp) i x hx))
    have hpart1 := (hlow l hl _ (F.compProj_diff i)).trans
      (mul_le_mul_of_nonneg_left hdiff_n (by positivity))
    have hpart2 : ‖l.prod (F.compProj i x)‖ ≤
        (K + (l.length : ℝ) * (C * (1 + (l.length : ℝ)) ^ j * (H * K + K))) * ‖x‖ := by
      simpa using hproj l hl [] (by simp) x hx
    rw [hsplit]
    calc ‖l.prod (x - F.compProj i x) + l.prod (F.compProj i x)‖
        ≤ ‖l.prod (x - F.compProj i x)‖ + ‖l.prod (F.compProj i x)‖ := norm_add_le _ _
      _ ≤ (C * (1 + (l.length : ℝ)) ^ j * (1 + K) + K +
            (l.length : ℝ) * (C * (1 + (l.length : ℝ)) ^ j * (H * K + K))) * ‖x‖ := by linarith
      _ ≤ (K + C * (1 + K) + C * (H * K + K)) * (1 + (l.length : ℝ)) ^ (j + 1) * ‖x‖ := by
          have hp : 1 ≤ (1 + (l.length : ℝ)) ^ j := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) l.length])
          have hp' : (1 + (l.length : ℝ)) ^ (j + 1) = (1 + (l.length : ℝ)) ^ j * (1 + (l.length : ℝ)) := pow_succ _ _
          have hlnn : (0 : ℝ) ≤ l.length := Nat.cast_nonneg l.length
          rw [hp']
          have hcoef : C * (1 + (l.length : ℝ)) ^ j * (1 + K) + K +
              (l.length : ℝ) * (C * (1 + (l.length : ℝ)) ^ j * (H * K + K)) ≤
              (K + C * (1 + K) + C * (H * K + K)) *
                ((1 + (l.length : ℝ)) ^ j * (1 + (l.length : ℝ))) := by
            have h1 : K ≤ K * ((1 + (l.length : ℝ)) ^ j * (1 + (l.length : ℝ))) :=
              le_mul_of_one_le_right hK0 (by nlinarith)
            have h2 : C * (1 + K) * (1 + (l.length : ℝ)) ^ j ≤
                C * (1 + K) * ((1 + (l.length : ℝ)) ^ j * (1 + (l.length : ℝ))) := by
              rw [← mul_assoc]
              exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg hC0 (by linarith)) (by positivity))
                (by linarith)
            have h3 : C * (H * K + K) * ((l.length : ℝ) * (1 + (l.length : ℝ)) ^ j) ≤
                C * (H * K + K) * ((1 + (l.length : ℝ)) ^ j * (1 + (l.length : ℝ))) := by
              have hc : 0 ≤ C * (H * K + K) := by positivity
              have hp_nn : 0 ≤ (1 + (l.length : ℝ)) ^ j := by positivity
              nlinarith
            have hK_le : K ≤ K * ((1 + (l.length : ℝ)) ^ j * (1 + (l.length : ℝ))) := h1
            have h2' : C * (1 + K) * (1 + (l.length : ℝ)) ^ j ≤
                C * (1 + K) * ((1 + (l.length : ℝ)) ^ j * (1 + (l.length : ℝ))) := h2
            nlinarith
          exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg x)

/-- Discrete Berger-Wang (bounded-radius form): if `𝒫 ⊆ Op E` is bounded and every nonempty
finite product has Gelfand radius `≤ 1`, then for any `0 ≤ η < 1`, all products scaled by `η`
are uniformly bounded. -/
theorem discrete_berger_wang_scaled [Nontrivial E] {Pset : Set (E →L[ℝ] E)}
    (hbd : ∃ H : ℝ, ∀ P ∈ Pset, ‖P‖ ≤ H)
    (hrad : ∀ l : List (E →L[ℝ] E), l ≠ [] → (∀ P ∈ l, P ∈ Pset) → gelfandRadius l.prod ≤ 1)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ l : List (E →L[ℝ] E), (∀ P ∈ l, P ∈ Pset) →
      ‖(l.map (η • ·)).prod‖ ≤ M := by
  obtain ⟨H₀, hH₀⟩ := hbd
  let H := max 1 H₀
  have hH1 : 1 ≤ H := le_max_left _ _
  have hH : ∀ P ∈ Pset, ‖P‖ ≤ H := fun P hP => (hH₀ P hP).trans (le_max_right _ _)
  let 𝒜 : Subalgebra ℝ (E →L[ℝ] E) := Algebra.adjoin ℝ Pset
  obtain ⟨F⟩ := exists_alg_flag 𝒜
  have hFr : 0 < F.r := by
    by_contra h0
    simp only [Nat.not_lt, Nat.le_zero] at h0
    have := F.last
    rw [h0, F.first] at this
    exact bot_ne_top this
  -- Choose a finite spanning set for 𝒜 consisting of finite products from Pset
  let prods : Set (E →L[ℝ] E) := {X | ∃ l : List (E →L[ℝ] E), (∀ P ∈ l, P ∈ Pset) ∧ X = l.prod}
  have hspan_prods : Submodule.span ℝ prods = 𝒜.toSubmodule := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨l, hl, rfl⟩
      induction l with
      | nil => exact 𝒜.one_mem
      | cons P l ih =>
        exact 𝒜.mul_mem (Algebra.subset_adjoin (hl P List.mem_cons_self))
          (ih fun P' hP' => hl P' (List.mem_cons_of_mem _ hP'))
    · let B : Subalgebra ℝ (E →L[ℝ] E) :=
        { carrier := (Submodule.span ℝ prods : Set (E →L[ℝ] E))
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
                refine Submodule.subset_span ⟨la ++ lb, ?_, by simp⟩
                intro P hP
                rcases List.mem_append.mp hP with h | h
                · exact hla P h
                · exact hlb P h
              | zero => simp
              | add b₁ b₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
              | smul c b _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
            | zero => simp
            | add a₁ a₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
            | smul c a _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
          algebraMap_mem' := fun r => by
            rw [Algebra.algebraMap_eq_smul_one]
            exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], by simp, by simp⟩) }
      exact Algebra.adjoin_le (S := B) (fun P hP => Submodule.subset_span ⟨[P], by simpa, by simp⟩)
  obtain ⟨s, hs_sub, _, hs_span, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ prods
  have hs_span_𝒜 : Submodule.span ℝ (↑s : Set (E →L[ℝ] E)) = 𝒜.toSubmodule := by
    rw [hs_span, hspan_prods]
  -- Bound diagonal projections on ALL products (empty and nonempty)
  choose Ki hKi_nn hKi_bd using fun i : Fin F.r => F.trace_control_on i hs_span_𝒜
  let K : ℝ := max (1 + ∑ i : Fin F.r, ‖F.compProj i‖)
    (1 + (∑ i : Fin F.r, Ki i) * ((s.card : ℝ) * (Module.finrank ℝ E : ℝ)))
  have hK1 : 1 ≤ K := le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonneg _))
    (le_max_left _ _)
  have hdiag : ∀ l : List (E →L[ℝ] E), (∀ P ∈ l, P ∈ Pset) →
      ∀ i : Fin F.r, ∀ x ∈ F.V (i.val + 1), ‖F.compProj i (l.prod x)‖ ≤ K * ‖x‖ := by
    intro l hl i x hx
    cases l with
    | nil =>
      simp only [List.prod_nil, one_apply_eq_self]
      calc ‖F.compProj i x‖
          ≤ ‖F.compProj i‖ * ‖x‖ := (F.compProj i).le_opNorm x
        _ ≤ K * ‖x‖ := by
            gcongr
            exact le_trans (by
              have := Finset.single_le_sum (fun j _ => norm_nonneg (F.compProj j)) (Finset.mem_univ i)
              linarith) (le_max_left _ _)
    | cons P l' =>
      have hl_mem : (P :: l').prod ∈ 𝒜 := by
        have h : ∀ w : List (E →L[ℝ] E), (∀ Q ∈ w, Q ∈ Pset) → w.prod ∈ 𝒜 := by
          intro w hw
          induction w with
          | nil => exact 𝒜.one_mem
          | cons Q w ih =>
            exact 𝒜.mul_mem (Algebra.subset_adjoin (hw Q List.mem_cons_self))
              (ih fun Q' hQ' => hw Q' (List.mem_cons_of_mem _ hQ'))
        exact h (P :: l') hl
      have htr_bd : ∀ Y ∈ s, |SwitchedDAE.tr E (Y * (P :: l').prod)| ≤ (Module.finrank ℝ E : ℝ) := by
        intro Y hY
        obtain ⟨lY, hlY, rfl⟩ := hs_sub hY
        have hmul_ne : lY ++ (P :: l') ≠ [] := by simp
        have hmul_mem : ∀ Q ∈ lY ++ (P :: l'), Q ∈ Pset := fun Q hQ =>
          (List.mem_append.mp hQ).elim (hlY Q) (hl Q)
        have hg : gelfandRadius (lY.prod * (P :: l').prod) ≤ 1 := by
          rw [← List.prod_append]
          exact hrad _ hmul_ne hmul_mem
        calc |SwitchedDAE.tr E (lY.prod * (P :: l').prod)|
            = ‖SwitchedDAE.tr E (lY.prod * (P :: l').prod)‖ := (Real.norm_eq_abs _).symm
          _ ≤ (Module.finrank ℝ E : ℝ) * gelfandRadius (lY.prod * (P :: l').prod) :=
              SwitchedDAE.trace_bound _
          _ ≤ (Module.finrank ℝ E : ℝ) * 1 := by gcongr
          _ = (Module.finrank ℝ E : ℝ) := mul_one _
      have hsum_tr : ∑ Y ∈ s, |SwitchedDAE.tr E (Y * (P :: l').prod)| ≤
          (s.card : ℝ) * (Module.finrank ℝ E : ℝ) := by
        calc ∑ Y ∈ s, |SwitchedDAE.tr E (Y * (P :: l').prod)|
            ≤ ∑ _ ∈ s, (Module.finrank ℝ E : ℝ) := Finset.sum_le_sum htr_bd
          _ = (s.card : ℝ) * (Module.finrank ℝ E : ℝ) := by simp
      calc ‖F.compProj i ((P :: l').prod x)‖
          ≤ Ki i * (∑ Y ∈ s, |SwitchedDAE.tr E (Y * (P :: l').prod)|) * ‖x‖ :=
            hKi_bd i (P :: l').prod hl_mem x hx
        _ ≤ Ki i * ((s.card : ℝ) * (Module.finrank ℝ E : ℝ)) * ‖x‖ := by
            have := hKi_nn i; gcongr
        _ ≤ K * ‖x‖ := by
            gcongr
            have hle_sum : Ki i ≤ ∑ j : Fin F.r, Ki j :=
              Finset.single_le_sum (fun j _ => hKi_nn j) (Finset.mem_univ i)
            have : Ki i * ((s.card : ℝ) * (Module.finrank ℝ E : ℝ)) ≤
                (∑ j : Fin F.r, Ki j) * ((s.card : ℝ) * (Module.finrank ℝ E : ℝ)) := by
              gcongr
            exact le_trans (by linarith) (le_max_right _ _)
  obtain ⟨C, hC1, hC_bd⟩ := F.level_bound hK1 hH1 (fun P hP => Algebra.subset_adjoin hP) hH hdiag
    (F.r - 1) (by omega)
  have htop : F.V (F.r - 1 + 1) = ⊤ := by rw [Nat.sub_add_cancel hFr, F.last]
  have hpoly_all : ∀ l : List (E →L[ℝ] E), (∀ P ∈ l, P ∈ Pset) →
      ‖l.prod‖ ≤ C * (1 + (l.length : ℝ)) ^ (F.r - 1) := by
    intro l hl
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    exact hC_bd l hl x (htop.symm ▸ trivial)
  have hC_nn_term : ∀ k : ℕ, 0 ≤ C * (1 + (k : ℝ)) ^ (F.r - 1) * η ^ k := fun k =>
    mul_nonneg (mul_nonneg (zero_le_one.trans hC1) (by positivity)) (pow_nonneg hη0 k)
  have htend : Tendsto (fun k : ℕ => C * (1 + (k : ℝ)) ^ (F.r - 1) * η ^ k) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le hη0 with rfl | hηpos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      simp [hk.ne']
    · have hc : 0 < -Real.log η := by
        linarith [Real.log_neg hηpos hη1]
      have h1 := ((isLittleO_pow_exp_pos_mul_atTop (F.r - 1) hc).tendsto_div_nhds_zero)
      have h2 : Tendsto (fun k : ℕ => ((k : ℝ) ^ (F.r - 1)) * η ^ k) atTop (𝓝 0) := by
        have hcomp := h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))
        refine hcomp.congr fun k => ?_
        dsimp
        rw [div_eq_mul_inv, ← Real.exp_neg,
          show -(-Real.log η * (k : ℝ)) = (k : ℝ) * Real.log η by ring,
          Real.exp_nat_mul, Real.exp_log hηpos]
      have h3 : Tendsto (fun k : ℕ => ((1 + (k : ℝ)) ^ (F.r - 1)) * η ^ k) atTop (𝓝 0) := by
        have hshift : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (F.r - 1) * η ^ (k + 1)) atTop (𝓝 0) :=
          h2.comp (tendsto_add_atTop_nat 1)
        refine (show Tendsto (fun k : ℕ => η⁻¹ * (((k + 1 : ℕ) : ℝ) ^ (F.r - 1) * η ^ (k + 1))) atTop (𝓝 0) by
          simpa using hshift.const_mul η⁻¹).congr fun k => ?_
        rw [Nat.cast_add, Nat.cast_one, pow_succ, add_comm (k : ℝ) 1]
        have hne : η ≠ 0 := hηpos.ne'
        field_simp [hne]
      simpa [mul_assoc] using h3.const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let M : ℝ := 1 + ∑ k ∈ Finset.range N, C * (1 + (k : ℝ)) ^ (F.r - 1) * η ^ k
  refine ⟨M, by
    change 1 ≤ 1 + ∑ k ∈ Finset.range N, C * (1 + (k : ℝ)) ^ (F.r - 1) * η ^ k
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range N) => hC_nn_term k],
    fun l hl => ?_⟩
  have hmap_prod : (l.map (η • ·)).prod = η ^ l.length • l.prod := by
    induction l with
    | nil => simp
    | cons P l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons,
        smul_mul_assoc, pow_succ']
      rw [ih (fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ)), mul_smul_comm, smul_smul]
  rw [hmap_prod, norm_smul, Real.norm_of_nonneg (pow_nonneg hη0 _)]
  calc η ^ l.length * ‖l.prod‖
      ≤ η ^ l.length * (C * (1 + (l.length : ℝ)) ^ (F.r - 1)) := by
        gcongr; exact hpoly_all l hl
    _ = C * (1 + (l.length : ℝ)) ^ (F.r - 1) * η ^ l.length := by ring
    _ ≤ M := by
        by_cases hlt : l.length < N
        · have := Finset.single_le_sum (fun k _ => hC_nn_term k) (Finset.mem_range.mpr hlt)
          linarith
        · have := (hN l.length (le_of_not_gt hlt)).le
          have hnn := Finset.sum_nonneg fun k (_ : k ∈ Finset.range N) => hC_nn_term k
          linarith

/-! ### Lemma 2.1: Constructing an adapted norm by grouping factors -/

theorem lemma_norm [Nontrivial E] {Tset : Set ((E →L[ℝ] E) × ℝ)} {b₀ b : ℝ}
    (hnn : ∀ p ∈ Tset, 0 ≤ p.2)
    (hshort : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ l : List ((E →L[ℝ] E) × ℝ),
      (∀ p ∈ l, p ∈ Tset) → (l.map Prod.snd).sum ≤ 1 → ‖(l.map Prod.fst).prod‖ ≤ C₀)
    (hlong : ∀ c : ℝ, b₀ < c → ∃ Cc : ℝ, 1 ≤ Cc ∧ ∀ p ∈ Tset, 1 ≤ p.2 →
      Real.exp (-c * p.2) * ‖p.1‖ ≤ Cc)
    (hrad : ∀ l : List ((E →L[ℝ] E) × ℝ), (∀ p ∈ l, p ∈ Tset) →
      gelfandRadius (l.map Prod.fst).prod ≤ Real.exp (b₀ * (l.map Prod.snd).sum))
    (hb : b₀ < b) :
    ∃ N : E → ℝ,
      N 0 = 0 ∧ (∀ x, x ≠ 0 → 0 < N x) ∧
      (∀ x y, N (x + y) ≤ N x + N y) ∧
      (∀ (r : ℝ) x, N (r • x) = |r| * N x) ∧
      (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ x, C₁ * ‖x‖ ≤ N x ∧ N x ≤ C₂ * ‖x‖) ∧
      (∀ p ∈ Tset, ∀ x, N (p.1 x) ≤ Real.exp (b * p.2) * N x) := by
  let c := (b₀ + b) / 2
  have hb₀c : b₀ < c := by simp only [c]; linarith
  have hcb : c < b := by simp only [c]; linarith
  obtain ⟨C₀, hC₀1, hC₀⟩ := hshort
  obtain ⟨Cc, hCc1, hCc⟩ := hlong c hb₀c
  let isGroup : List ((E →L[ℝ] E) × ℝ) → Prop := fun l =>
    (∀ p ∈ l, p ∈ Tset) ∧ 1 ≤ (l.map Prod.snd).sum ∧
    ∃ pre last, l = pre ++ [last] ∧ (pre.map Prod.snd).sum < 1
  let Pset : Set (E →L[ℝ] E) :=
    {X | ∃ l, isGroup l ∧ X = Real.exp (-c * (l.map Prod.snd).sum) • (l.map Prod.fst).prod}
  have hsum_nn : ∀ l : List ((E →L[ℝ] E) × ℝ), (∀ p ∈ l, p ∈ Tset) → 0 ≤ (l.map Prod.snd).sum :=
    fun l hl => List.sum_nonneg fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact hnn p (hl p hp)
  have hP_bd : ∃ H : ℝ, ∀ P ∈ Pset, ‖P‖ ≤ H := by
    refine ⟨C₀ * Real.exp |c| * max (C₀ * Real.exp |c|) Cc, ?_⟩
    rintro _ ⟨l, ⟨hl_mem, _, pre, last, rfl, hpre_lt⟩, rfl⟩
    have hpre_mem : ∀ p ∈ pre, p ∈ Tset := fun p hp => hl_mem p (List.mem_append_left _ hp)
    have hlast_mem : last ∈ Tset := hl_mem last (List.mem_append_right _ (List.mem_singleton_self _))
    have hsum_eq : ((pre ++ [last]).map Prod.snd).sum = (pre.map Prod.snd).sum + last.2 := by simp
    have hpre_nn : 0 ≤ (pre.map Prod.snd).sum := hsum_nn pre hpre_mem
    have hlast_nn : 0 ≤ last.2 := hnn last hlast_mem
    have hpre_exp : Real.exp (-c * (pre.map Prod.snd).sum) ≤ Real.exp |c| :=
      Real.exp_le_exp.mpr (by nlinarith [neg_le_abs c, le_abs_self c])
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      show ((pre ++ [last]).map Prod.fst).prod = (pre.map Prod.fst).prod * last.1 by simp,
      hsum_eq, mul_add, Real.exp_add]
    have hpre_n : ‖(pre.map Prod.fst).prod‖ ≤ C₀ := hC₀ pre hpre_mem hpre_lt.le
    have hlast_bd : Real.exp (-c * last.2) * ‖last.1‖ ≤ max (C₀ * Real.exp |c|) Cc := by
      by_cases h1 : 1 ≤ last.2
      · exact (hCc last hlast_mem h1).trans (le_max_right _ _)
      · have hln : ‖last.1‖ ≤ C₀ := by
          simpa using hC₀ [last] (by simpa) (by simpa using le_of_not_ge h1)
        have hexp_l : Real.exp (-c * last.2) ≤ Real.exp |c| :=
          Real.exp_le_exp.mpr (by nlinarith [neg_le_abs c, le_abs_self c])
        exact le_trans (mul_le_mul hexp_l hln (norm_nonneg _) (Real.exp_pos _).le)
          (by rw [mul_comm]; exact le_max_left _ _)
    calc Real.exp (-c * (pre.map Prod.snd).sum) * Real.exp (-c * last.2) *
            ‖(pre.map Prod.fst).prod * last.1‖
        ≤ Real.exp (-c * (pre.map Prod.snd).sum) * Real.exp (-c * last.2) *
            (‖(pre.map Prod.fst).prod‖ * ‖last.1‖) := by gcongr; exact norm_mul_le _ _
      _ = ‖(pre.map Prod.fst).prod‖ * Real.exp (-c * (pre.map Prod.snd).sum) *
            (Real.exp (-c * last.2) * ‖last.1‖) := by ring
      _ ≤ C₀ * Real.exp |c| * max (C₀ * Real.exp |c|) Cc := by gcongr
  have hP_rad : ∀ gs : List (E →L[ℝ] E), gs ≠ [] → (∀ P ∈ gs, P ∈ Pset) → gelfandRadius gs.prod ≤ 1 := by
    intro gs _ hgs
    have hex : ∀ gs : List (E →L[ℝ] E), (∀ P ∈ gs, P ∈ Pset) →
        ∃ l : List ((E →L[ℝ] E) × ℝ), (∀ p ∈ l, p ∈ Tset) ∧
          gs.prod = Real.exp (-c * (l.map Prod.snd).sum) • (l.map Prod.fst).prod := by
      intro w hw
      induction w with
      | nil => exact ⟨[], by simp, by simp⟩
      | cons P w ih =>
        obtain ⟨lP, ⟨hlP, _, _⟩, rfl⟩ := hw P List.mem_cons_self
        obtain ⟨lw, hlw, hprod⟩ := ih (fun Q hQ => hw Q (List.mem_cons_of_mem _ hQ))
        refine ⟨lP ++ lw, fun p hp => (List.mem_append.mp hp).elim (hlP p) (hlw p), ?_⟩
        simp only [List.prod_cons, hprod, smul_mul_assoc, mul_smul_comm, smul_smul,
          List.map_append, List.prod_append, List.sum_append, mul_add, Real.exp_add]
        congr 1; ring
    obtain ⟨l, hl, heq⟩ := hex gs hgs
    rw [heq, gelfandRadius_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-c * (l.map Prod.snd).sum) * gelfandRadius (l.map Prod.fst).prod
        ≤ Real.exp (-c * (l.map Prod.snd).sum) * Real.exp (b₀ * (l.map Prod.snd).sum) := by
          gcongr; exact hrad l hl
      _ = Real.exp ((b₀ - c) * (l.map Prod.snd).sum) := by rw [← Real.exp_add]; ring_nf
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hsum_nn l hl])
  let η := Real.exp (-(b - c))
  obtain ⟨M, hM1, hM⟩ := discrete_berger_wang_scaled (η := η) hP_bd hP_rad (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith))
  have hsplit_groups : ∀ l : List ((E →L[ℝ] E) × ℝ), (∀ p ∈ l, p ∈ Tset) →
      ∃ (gs : List (E →L[ℝ] E)) (tail : List ((E →L[ℝ] E) × ℝ)),
        (∀ P ∈ gs, P ∈ Pset) ∧ (∀ p ∈ tail, p ∈ Tset) ∧ (tail.map Prod.snd).sum < 1 ∧
        Real.exp (-b * (l.map Prod.snd).sum) * ‖(l.map Prod.fst).prod‖ ≤
          M * C₀ * Real.exp |b| := by
    have hdecomp : ∀ l : List ((E →L[ℝ] E) × ℝ), (∀ p ∈ l, p ∈ Tset) →
        ∃ (groups : List (List ((E →L[ℝ] E) × ℝ))) (tail : List ((E →L[ℝ] E) × ℝ)),
          l = groups.flatten ++ tail ∧
          (∀ g ∈ groups, isGroup g) ∧
          (∀ p ∈ tail, p ∈ Tset) ∧ (tail.map Prod.snd).sum < 1 := by
      intro l hl
      induction l using List.reverseRecOn with
      | nil => exact ⟨[], [], by simp, by simp, by simp, by simp⟩
      | append_singleton l a ih =>
        obtain ⟨hl', ha'⟩ := List.forall_mem_append.mp hl
        have ha : a ∈ Tset := ha' a List.mem_cons_self
        obtain ⟨groups, tail, heq, hgs, htail, htsum⟩ := ih hl'
        by_cases h1 : (tail.map Prod.snd).sum + a.2 < 1
        · refine ⟨groups, tail ++ [a], by rw [heq, List.append_assoc], hgs,
            fun p hp => (List.mem_append.mp hp).elim (htail p) (fun h => by rw [List.mem_singleton.mp h]; exact ha),
            by simpa using h1⟩
        · have hge : 1 ≤ ((tail ++ [a]).map Prod.snd).sum := by
            simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
            linarith
          have hgrp : isGroup (tail ++ [a]) :=
            ⟨fun p hp => (List.mem_append.mp hp).elim (htail p) (fun h => by rw [List.mem_singleton.mp h]; exact ha),
             hge, tail, a, rfl, htsum⟩
          refine ⟨groups ++ [tail ++ [a]], [], by simp [heq, List.append_assoc],
            fun g hg => by
              rcases List.mem_append.mp hg with h | h
              · exact hgs g h
              · rw [List.mem_singleton.mp h]; exact hgrp,
            by simp, by simp⟩
    intro l hl
    obtain ⟨groups, tail, heq, hgs, htail, htsum⟩ := hdecomp l hl
    let gs : List (E →L[ℝ] E) :=
      groups.map fun g => Real.exp (-c * (g.map Prod.snd).sum) • (g.map Prod.fst).prod
    have hgs_mem : ∀ P ∈ gs, P ∈ Pset := by
      intro P hP
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hP
      exact ⟨g, hgs g hg, rfl⟩
    refine ⟨gs, tail, hgs_mem, htail, htsum, ?_⟩
    have hsum_groups : (l.map Prod.snd).sum =
        (groups.map fun g => (g.map Prod.snd).sum).sum + (tail.map Prod.snd).sum := by
      rw [heq, List.map_append, List.sum_append, List.map_flatten, List.sum_flatten]
      congr 1; simp [List.map_map, Function.comp_def]
    have hprod_groups : (l.map Prod.fst).prod =
        (groups.map fun g => (g.map Prod.fst).prod).prod * (tail.map Prod.fst).prod := by
      rw [heq, List.map_append, List.prod_append, List.map_flatten, List.prod_flatten]
      congr 1; simp [List.map_map, Function.comp_def]
    have hscale_groups : (gs.map (η • ·)).prod =
        Real.exp (-c * (groups.map fun g => (g.map Prod.snd).sum).sum -
          (b - c) * (groups.length : ℝ)) • (groups.map fun g => (g.map Prod.fst).prod).prod := by
      dsimp only [gs]
      clear heq hsum_groups hprod_groups hgs_mem hgs
      induction groups with
      | nil => simp
      | cons g rest ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons,
          smul_mul_assoc, smul_smul, η, ← Real.exp_add]
        rw [ih]
        simp only [mul_smul_comm, smul_smul, ← Real.exp_add]
        congr 2; push_cast; ring
    have hgroups_norm : Real.exp (-b * (groups.map fun g => (g.map Prod.snd).sum).sum) *
        ‖(groups.map fun g => (g.map Prod.fst).prod).prod‖ ≤ M := by
      have hlen_le : (groups.length : ℝ) ≤ (groups.map fun g => (g.map Prod.snd).sum).sum := by
        clear heq hsum_groups hprod_groups hgs_mem hscale_groups gs
        induction groups with
        | nil => simp
        | cons g rest ih =>
          have h1 : 1 ≤ (g.map Prod.snd).sum := (hgs g List.mem_cons_self).2.1
          have h2 := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
          linarith
      have hM_app := hM gs hgs_mem
      rw [hscale_groups, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hM_app
      refine le_trans ?_ hM_app
      gcongr
      nlinarith
    have htail_norm : Real.exp (-b * (tail.map Prod.snd).sum) * ‖(tail.map Prod.fst).prod‖ ≤
        C₀ * Real.exp |b| := by
      have htn := hC₀ tail htail htsum.le
      have hts0 := hsum_nn tail htail
      have hte : Real.exp (-b * (tail.map Prod.snd).sum) ≤ Real.exp |b| :=
        Real.exp_le_exp.mpr (by nlinarith [neg_le_abs b, le_abs_self b])
      rw [mul_comm C₀]
      exact mul_le_mul hte htn (norm_nonneg _) (Real.exp_pos _).le
    rw [hsum_groups, hprod_groups, mul_add, Real.exp_add]
    calc Real.exp (-b * (groups.map fun g => (g.map Prod.snd).sum).sum) *
            Real.exp (-b * (tail.map Prod.snd).sum) *
            ‖(groups.map fun g => (g.map Prod.fst).prod).prod * (tail.map Prod.fst).prod‖
        ≤ Real.exp (-b * (groups.map fun g => (g.map Prod.snd).sum).sum) *
            Real.exp (-b * (tail.map Prod.snd).sum) *
            (‖(groups.map fun g => (g.map Prod.fst).prod).prod‖ * ‖(tail.map Prod.fst).prod‖) := by
          gcongr; exact norm_mul_le _ _
      _ = (Real.exp (-b * (groups.map fun g => (g.map Prod.snd).sum).sum) *
            ‖(groups.map fun g => (g.map Prod.fst).prod).prod‖) *
          (Real.exp (-b * (tail.map Prod.snd).sum) * ‖(tail.map Prod.fst).prod‖) := by ring
      _ ≤ M * (C₀ * Real.exp |b|) := by gcongr
      _ = M * C₀ * Real.exp |b| := by ring
  let B := M * C₀ * Real.exp |b|
  have hB1 : 1 ≤ B := by
    have he : 1 ≤ Real.exp |b| := Real.one_le_exp (abs_nonneg b)
    have hmc : 1 ≤ M * C₀ := one_le_mul_of_one_le_of_one_le hM1 hC₀1
    exact one_le_mul_of_one_le_of_one_le hmc he
  let valSet : E → Set ℝ := fun x =>
    {r : ℝ | ∃ l : List ((E →L[ℝ] E) × ℝ), (∀ p ∈ l, p ∈ Tset) ∧
      r = Real.exp (-b * (l.map Prod.snd).sum) * ‖(l.map Prod.fst).prod x‖}
  have hval_ne : ∀ x, (valSet x).Nonempty := fun x => ⟨‖x‖, [], by simp, by simp⟩
  have hval_bdd : ∀ x, BddAbove (valSet x) := fun x => by
    refine ⟨B * ‖x‖, ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    obtain ⟨_, _, _, _, _, hbd⟩ := hsplit_groups l hl
    calc Real.exp (-b * (l.map Prod.snd).sum) * ‖(l.map Prod.fst).prod x‖
        ≤ Real.exp (-b * (l.map Prod.snd).sum) * (‖(l.map Prod.fst).prod‖ * ‖x‖) := by
          gcongr; exact (l.map Prod.fst).prod.le_opNorm x
      _ = (Real.exp (-b * (l.map Prod.snd).sum) * ‖(l.map Prod.fst).prod‖) * ‖x‖ := by ring
      _ ≤ B * ‖x‖ := by gcongr
  let N : E → ℝ := fun x => sSup (valSet x)
  have hN_ge : ∀ x, ‖x‖ ≤ N x := fun x => le_csSup (hval_bdd x) ⟨[], by simp, by simp⟩
  have hN_le : ∀ x, N x ≤ B * ‖x‖ := fun x => csSup_le (hval_ne x) (by
    rintro _ ⟨l, hl, rfl⟩
    obtain ⟨_, _, _, _, _, hbd⟩ := hsplit_groups l hl
    calc Real.exp (-b * (l.map Prod.snd).sum) * ‖(l.map Prod.fst).prod x‖
        ≤ Real.exp (-b * (l.map Prod.snd).sum) * (‖(l.map Prod.fst).prod‖ * ‖x‖) := by
          gcongr; exact (l.map Prod.fst).prod.le_opNorm x
      _ = (Real.exp (-b * (l.map Prod.snd).sum) * ‖(l.map Prod.fst).prod‖) * ‖x‖ := by ring
      _ ≤ B * ‖x‖ := by gcongr)
  refine ⟨N, ?_, ?_, ?_, ?_, ⟨1, B, zero_lt_one, by linarith, fun x => ⟨by simpa using hN_ge x, hN_le x⟩⟩, ?_⟩
  · exact le_antisymm (by simpa using hN_le 0) (by simpa using hN_ge 0)
  · intro x hx; exact lt_of_lt_of_le (norm_pos_iff.mpr hx) (hN_ge x)
  · intro x y
    refine csSup_le (hval_ne (x + y)) ?_
    rintro _ ⟨l, hl, rfl⟩
    calc Real.exp (-b * (l.map Prod.snd).sum) * ‖(l.map Prod.fst).prod (x + y)‖
        = Real.exp (-b * (l.map Prod.snd).sum) *
            ‖(l.map Prod.fst).prod x + (l.map Prod.fst).prod y‖ := by rw [map_add]
      _ ≤ Real.exp (-b * (l.map Prod.snd).sum) *
            (‖(l.map Prod.fst).prod x‖ + ‖(l.map Prod.fst).prod y‖) := by
          gcongr; exact norm_add_le _ _
      _ = Real.exp (-b * (l.map Prod.snd).sum) * ‖(l.map Prod.fst).prod x‖ +
          Real.exp (-b * (l.map Prod.snd).sum) * ‖(l.map Prod.fst).prod y‖ := by ring
      _ ≤ N x + N y := add_le_add (le_csSup (hval_bdd x) ⟨l, hl, rfl⟩)
          (le_csSup (hval_bdd y) ⟨l, hl, rfl⟩)
  · intro r x
    have hge : |r| * N x ≤ N (r • x) := by
      rcases eq_or_lt_of_le (abs_nonneg r) with hr0 | hrp
      · have hr : r = 0 := abs_eq_zero.mp hr0.symm
        subst hr; simp [le_antisymm (by simpa using hN_le 0) (by simpa using hN_ge 0)]
      · rw [← le_div_iff₀' hrp]
        refine csSup_le (hval_ne x) ?_
        rintro _ ⟨l, hl, rfl⟩
        have hmem : Real.exp (-b * (l.map Prod.snd).sum) * ‖(l.map Prod.fst).prod (r • x)‖ ∈ valSet (r • x) :=
          ⟨l, hl, rfl⟩
        have hle := le_csSup (hval_bdd (r • x)) hmem
        rw [map_smul, norm_smul, Real.norm_eq_abs] at hle
        rw [le_div_iff₀' hrp]
        linarith
    have hle : N (r • x) ≤ |r| * N x := by
      refine csSup_le (hval_ne (r • x)) ?_
      rintro _ ⟨l, hl, rfl⟩
      rw [map_smul, norm_smul, Real.norm_eq_abs,
        show Real.exp (-b * (l.map Prod.snd).sum) * (|r| * ‖(l.map Prod.fst).prod x‖) =
          |r| * (Real.exp (-b * (l.map Prod.snd).sum) * ‖(l.map Prod.fst).prod x‖) by ring]
      exact mul_le_mul_of_nonneg_left (le_csSup (hval_bdd x) ⟨l, hl, rfl⟩) (abs_nonneg r)
    exact le_antisymm hle hge
  · intro p hp x
    have hle : Real.exp (-b * p.2) * N (p.1 x) ≤ N x := by
      have hpos : 0 < Real.exp (-b * p.2) := Real.exp_pos _
      rw [← le_div_iff₀' hpos]
      refine csSup_le (hval_ne (p.1 x)) ?_
      rintro _ ⟨l, hl, rfl⟩
      have hmem : Real.exp (-b * ((l ++ [p]).map Prod.snd).sum) *
          ‖((l ++ [p]).map Prod.fst).prod x‖ ∈ valSet x :=
        ⟨l ++ [p], fun q hq => (List.mem_append.mp hq).elim (hl q) (fun h => by rw [List.mem_singleton.mp h]; exact hp), rfl⟩
      have hsup := le_csSup (hval_bdd x) hmem
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        List.prod_append, List.prod_singleton, mul_add, Real.exp_add,
        mul_apply_eq_comp] at hsup
      rw [le_div_iff₀' hpos]
      linarith
    calc N (p.1 x) = Real.exp (b * p.2) * (Real.exp (-b * p.2) * N (p.1 x)) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (b * p.2) * N x := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

end AlgFlagProofs

end ImpulsiveProof

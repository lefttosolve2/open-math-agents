import OMAStatements.S_arxiv_2303_04446

/-!
# Counterexample to completeness of the polynomial direct instability test

An observable finite-dimensional system has a positive definite finite-time
Gramian. Running its evolution backward gives a Lyapunov inequality on the
kernel of the observation map after a scalar shift of the generator. Here the
observation map records the two boundary residuals. The shift by the reaction
coefficient makes the polynomial part of the generator nilpotent. Together
with the boundary conditions this proves observability at every order, even
though the coupled differential equations admit a strictly growing cosine mode.
-/

open Set Filter MeasureTheory ContinuousLinearMap NormedSpace
open scoped InnerProductSpace Topology

namespace ReactionGramian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def observation (L : E →L[ℝ] E) (U : E →L[ℝ] F) (x : E) (t : ℝ) : F :=
  U ((NormedSpace.exp (t • (-L))) x)

lemma observation_deriv (L : E →L[ℝ] E) (U : E →L[ℝ] F) (x : E) (t : ℝ) :
    HasDerivAt (observation L U x) (-observation L U (L x) t) t := by
  have h := hasDerivAt_exp_smul_const (-L) t
  have k := (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt t h
  have k' := U.hasFDerivAt.comp_hasDerivAt t k
  change HasDerivAt (fun s => U ((NormedSpace.exp (s • (-L))) x)) _ t
  simpa [observation, Function.comp_def] using k'

lemma observation_cont (L : E →L[ℝ] E) (U : E →L[ℝ] F) (x : E) :
    Continuous (observation L U x) :=
  continuous_iff_continuousAt.mpr fun t => (observation_deriv L U x t).continuousAt

noncomputable def gram (L : E →L[ℝ] E) (U : E →L[ℝ] F) (x y : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, ⟪observation L U x t, observation L U y t⟫_ℝ

omit [CompleteSpace E] in
lemma gram_symm (L : E →L[ℝ] E) (U : E →L[ℝ] F) (x y : E) :
    gram L U x y = gram L U y x := by
  unfold gram
  congr with t
  exact real_inner_comm _ _

lemma observation_inner_cont (L : E →L[ℝ] E) (U : E →L[ℝ] F) (x y : E) :
    Continuous (fun t => ⟪observation L U x t, observation L U y t⟫_ℝ) :=
  (observation_cont L U x).inner (observation_cont L U y)

lemma gram_add (L : E →L[ℝ] E) (U : E →L[ℝ] F) (x y z : E) :
    gram L U (x + y) z = gram L U x z + gram L U y z := by
  unfold gram
  simp only [observation, map_add, inner_add_left]
  exact intervalIntegral.integral_add ((observation_inner_cont L U x z).intervalIntegrable 0 1)
    ((observation_inner_cont L U y z).intervalIntegrable 0 1)

omit [CompleteSpace E] in
lemma gram_smul (L : E →L[ℝ] E) (U : E →L[ℝ] F) (c : ℝ) (x y : E) :
    gram L U (c • x) y = c * gram L U x y := by
  unfold gram
  simp only [observation, map_smul, real_inner_smul_left, intervalIntegral.integral_const_mul]

lemma gram_identity (L : E →L[ℝ] E) (U : E →L[ℝ] F) (x : E) :
    -2 * gram L U (L x) x =
      ‖observation L U x 1‖ ^ 2 - ‖U x‖ ^ 2 := by
  have hderiv (t : ℝ) :
      HasDerivAt (fun t => ⟪observation L U x t, observation L U x t⟫_ℝ)
        (-2 * ⟪observation L U (L x) t, observation L U x t⟫_ℝ) t := by
    have hh := HasDerivAt.inner ℝ (observation_deriv L U x t) (observation_deriv L U x t)
    have he : (-2 * ⟪observation L U (L x) t, observation L U x t⟫_ℝ) =
        ⟪observation L U x t, -observation L U (L x) t⟫_ℝ +
          ⟪-observation L U (L x) t, observation L U x t⟫_ℝ := by
      rw [inner_neg_left, inner_neg_right, real_inner_comm (observation L U x t)]
      ring
    rwa [he]
  have hcont := (observation_inner_cont L U (L x) x).const_mul (-2)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable 0 1)
  simpa [gram, intervalIntegral.integral_const_mul, real_inner_self_eq_norm_sq,
    show observation L U x 0 = U x by simp [observation]] using h

lemma observations_vanish (L : E →L[ℝ] E) (U : E →L[ℝ] F)
    (x : E) (h : ∀ t ∈ Ioo (0 : ℝ) 1, observation L U x t = 0) :
    ∀ k : ℕ, U ((L ^ k) x) = 0 := by
  have hv (k : ℕ) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      observation L U ((L ^ k) x) t = 0 := by
    induction k generalizing t with
    | zero => simpa using h t ht
    | succ k ih =>
      have hh : observation L U ((L ^ k) x) =ᶠ[𝓝 t] (fun _ => 0) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact ih s hs
      have hz := ((hasDerivAt_const t (0 : F)).congr_of_eventuallyEq hh).unique
        (observation_deriv L U ((L ^ k) x) t)
      simpa [pow_succ', mul_apply] using hz.symm
  intro k
  have hclosed : IsClosed (observation L U ((L ^ k) x) ⁻¹' ({0} : Set F)) :=
    isClosed_singleton.preimage (observation_cont L U ((L ^ k) x))
  have hsubset : Ioo (0 : ℝ) 1 ⊆ (observation L U ((L ^ k) x)) ⁻¹' {0} := fun t ht => hv k t ht
  have hz : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]
    norm_num
  have hmem := (closure_minimal hsubset hclosed) hz
  simpa [observation] using hmem

lemma gram_pos (L : E →L[ℝ] E) (U : E →L[ℝ] F)
    (hObs : ∀ x, (∀ k : ℕ, U ((L ^ k) x) = 0) → x = 0) (x : E) (hx : x ≠ 0) :
    0 < gram L U x x := by
  have hc := ((observation_cont L U x).norm.pow 2)
  obtain ⟨t, ht, hne⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, observation L U x t ≠ 0 := by
    by_contra! h
    exact hx (hObs x (observations_vanish L U x h))
  have hnon : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ‖observation L U x t‖ ^ 2 := fun t _ => sq_nonneg _
  have hp : 0 < ‖observation L U x t‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) _
  rw [gram]
  simp_rw [real_inner_self_eq_norm_sq]
  let S := ((fun t => ‖observation L U x t‖ ^ 2) ⁻¹' Ioi 0) ∩ Ioo 0 1
  have hS : IsOpen S := (isOpen_Ioi.preimage hc).inter isOpen_Ioo
  have htS : t ∈ S := ⟨hp, ht⟩
  refine (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _) (hc.intervalIntegrable 0 1)).2 ?_
  refine ⟨by norm_num, ?_⟩
  apply (hS.measure_pos volume ⟨t, htS⟩).trans_le
  apply measure_mono
  intro a ha
  exact ⟨Function.mem_support.mpr (ne_of_gt ha.1), Ioo_subset_Ioc_self ha.2⟩

end ReactionGramian
open OMA.S_arxiv_2303_04446 Polynomial Set
open scoped InnerProductSpace

namespace ReactionModel

private noncomputable def system : System :=
  ⟨1, 2, Real.pi / 2, Real.pi / 2, -1, -2, 1⟩

private lemma growing : GrowingMode system := by
  refine ⟨1, 1, Real.cos, by norm_num, Real.contDiff_cos, Or.inl (by norm_num), ?_, ?_, ?_, ?_⟩
  · norm_num [system]
  · simp [system]
  · norm_num [system, Real.deriv_cos]
  · intro t _
    simp [system, Real.deriv_sin]
    ring

private noncomputable def shifted (n : ℕ) : Module.End ℝ (States n) :=
  generator system n - (2 : ℝ) • LinearMap.id

private lemma shifted_first (n : ℕ) (v : States n) :
    (shifted n v).1 = -3 * v.1 - 2 * (v.2 : Polynomial ℝ).derivative.eval (Real.pi / 2) := by
  simp [shifted, generator, diff, system]
  ring

private lemma shifted_second (n : ℕ) (v : States n) :
    ((shifted n v).2 : Polynomial ℝ) = (v.2 : Polynomial ℝ).derivative.derivative := by
  simp [shifted, generator, diff, system]

private lemma zero_of_boundary_and_shift (n : ℕ) (v : States n)
    (hv : Boundary system v) (hs : shifted n v = 0) : v = 0 := by
  have hpp : (v.2 : Polynomial ℝ).derivative.derivative = 0 := by
    rw [← shifted_second, hs]
    rfl
  have hdeg : (v.2 : Polynomial ℝ).natDegree ≤ 1 := by
    have hNat := Polynomial.derivative_eq_zero.mp hpp
    rw [natDegree_derivative] at hNat
    omega
  obtain ⟨a,b,hab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg
  have h₁ : b = v.1 := by simpa [Boundary, system, hab] using hv.1
  have h₂ : a * (Real.pi / 2) + b = 0 := by simpa [Boundary, system, hab] using hv.2
  have h₃ := shifted_first n v
  rw [hs, hab] at h₃
  simp only [Prod.fst_zero, derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C] at h₃
  have h₄ : a * (Real.pi / 2 - 2 / 3) = 0 := by
    linear_combination h₂ - h₁ - h₃ / 3
  have h₅ : a = 0 := (mul_eq_zero.mp h₄).resolve_right (by linarith [Real.pi_gt_three])
  apply Prod.ext
  · change v.1 = 0
    simpa [h₅] using h₃
  · apply Subtype.ext
    rw [hab, h₅]
    simp [h₅] at h₂
    simp [h₂]

private noncomputable def biased (n : ℕ) : Module.End ℝ (States n) :=
  generator system n + LinearMap.id

private lemma shifted_eq (n : ℕ) :
    shifted n = biased n - (3 : ℝ) • LinearMap.id := by
  unfold shifted biased
  module

private noncomputable def obsRaw (n : ℕ) : States n →ₗ[ℝ] (Fin 2 → ℝ) where
    toFun := fun v => ![(v.2 : Polynomial ℝ).eval 0 - v.1, (v.2 : Polynomial ℝ).eval system.length]
    map_add' := by
      intro u v
      ext i
      fin_cases i
      · simp [sub_eq_add_neg]
        ring
      · simp
    map_smul' := by
      intro c v
      ext i
      fin_cases i
      · simp [smul_eq_mul]
        ring
      · simp [smul_eq_mul]

private noncomputable def obsLinear (n : ℕ) : States n →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.comp (obsRaw n)

private lemma obs_zero_iff (n : ℕ) (v : States n) :
    obsLinear n v = 0 ↔ Boundary system v := by
  have h : (obsLinear n v = 0) ↔
      (![ (v.2 : Polynomial ℝ).eval 0 - v.1, (v.2 : Polynomial ℝ).eval system.length]
        : Fin 2 → ℝ) = 0 := by
    simp [obsLinear, obsRaw]
  rw [h]
  constructor
  · intro h
    have h0 := congr_fun h (0 : Fin 2)
    have h1 := congr_fun h (1 : Fin 2)
    exact ⟨by simpa [system, sub_eq_zero] using h0, by simpa using h1⟩
  · intro h
    funext i
    fin_cases i
    · simpa [system, sub_eq_zero] using h.1
    · simpa using h.2

private def Invisible (n : ℕ) (v : States n) : Prop :=
  ∀ k : ℕ, obsLinear n (((biased n)^k) v) = 0

private lemma invShift {n : ℕ} {v : States n} (h : Invisible n v) :
    Invisible n (shifted n v) := by
  intro k
  rw [shifted_eq]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul]
  rw [← Module.End.mul_apply, ← pow_succ, h (k + 1), h k, smul_zero, sub_zero]

private lemma invisible_iter {n : ℕ} {v : States n} (h : Invisible n v) (k : ℕ) :
    Invisible n (((shifted n)^k) v) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa only [pow_succ', Module.End.mul_apply] using invShift ih

private lemma invisible_boundary {n : ℕ} {v : States n} (h : Invisible n v) :
    Boundary system v := by
  apply (obs_zero_iff n v).1
  simpa using h 0

private lemma shifted_iter {n : ℕ} (v : States n) (k : ℕ) :
    ((((shifted n)^k) v).2 : Polynomial ℝ) = derivative^[2*k] (v.2 : Polynomial ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, shifted_second, ih,
      show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add_apply]
    rfl

private lemma invisible_zero (n : ℕ) (v : States n) (hv : Invisible n v) : v = 0 := by
  have ht : ((shifted n)^n) v = 0 := by
    have hp : derivative^[n] (v.2 : Polynomial ℝ) = 0 :=
      iterate_derivative_eq_zero_of_degree_lt (mem_degreeLT.1 v.2.property)
    have hp2 : derivative^[2*n] (v.2 : Polynomial ℝ) = 0 := by
      rw [two_mul, Function.iterate_add_apply, hp]
      exact Function.iterate_fixed derivative_zero n
    have hz := shifted_iter v n
    rw [hp2] at hz
    have hb := (invisible_boundary (invisible_iter hv n)).1
    rw [hz] at hb
    apply Prod.ext
    · simpa [system] using hb.symm
    · exact Subtype.ext hz
  have descend (k : ℕ) (x : States n) (hx : Invisible n x)
      (hk : ((shifted n)^k) x = 0) : x = 0 := by
    induction k generalizing x with
    | zero => simpa using hk
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply] at hk
      exact zero_of_boundary_and_shift n x (invisible_boundary hx)
        (ih (shifted n x) (invShift hx) hk)
  exact descend n v hv ht

open ReactionGramian

private lemma feasible_all (n : ℕ) : Feasible system n := by
  let e : States n ≃ₗ[ℝ] ℝ × (Fin n → ℝ) :=
    (LinearEquiv.refl ℝ ℝ).prodCongr (degreeLTEquiv ℝ n)
  let L : (ℝ × (Fin n → ℝ)) →L[ℝ] (ℝ × (Fin n → ℝ)) :=
    (e.toLinearMap.comp ((biased n).comp e.symm.toLinearMap)).toContinuousLinearMap
  let U : (ℝ × (Fin n → ℝ)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((obsLinear n).comp e.symm.toLinearMap).toContinuousLinearMap
  have hL (v : States n) : L (e v) = e (biased n v) := by
    simp [L]
  have hU (v : States n) : U (e v) = obsLinear n v := by
    simp [U]
  have hpowers (v : States n) (k : ℕ) : (L^k) (e v) = e ((biased n ^ k) v) := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ', mul_apply_eq_comp, Module.End.mul_apply, ih, hL]
  have hObs (x : ℝ × (Fin n → ℝ)) (hx : ∀ k : ℕ, U ((L^k) x) = 0) : x = 0 := by
    obtain ⟨v, rfl⟩ := e.surjective x
    have hh : Invisible n v := by
      intro k
      simpa only [hpowers, hU] using hx k
    rw [invisible_zero n v hh, map_zero]
  let Q : LinearMap.BilinForm ℝ (States n) := {
    toFun := fun v => {
      toFun := fun w => gram L U (e v) (e w)
      map_add' := fun a b => by
        rw [map_add, gram_symm L U (e v), gram_add]
        rw [gram_symm L U (e a), gram_symm L U (e b)]
      map_smul' := fun a w => by
        rw [map_smul, gram_symm L U (e v), gram_smul, gram_symm L U (e w)]
        rfl }
    map_add' := fun a b => by
      apply LinearMap.ext
      intro w
      change gram L U (e (a + b)) (e w) = _
      rw [map_add, gram_add]
      rfl
    map_smul' := fun a v => by
      apply LinearMap.ext
      intro w
      change gram L U (e (a • v)) (e w) = _
      rw [map_smul, gram_smul]
      rfl }
  have hpos (v : States n) (hv : v ≠ 0) : 0 < Q v v :=
    gram_pos L U hObs (e v) (fun h => hv (e.injective (h.trans e.map_zero.symm)))
  refine ⟨Q, fun _ _ => gram_symm _ _ _ _, hpos, ?_⟩
  intro v hv hb
  have hId := gram_identity L U (e v)
  rw [hU, (obs_zero_iff n v).2 hb, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    sub_zero, hL] at hId
  have hB : e (biased n v) = e (generator system n v) + e v := by simp [biased]
  rw [hB, gram_add] at hId
  change gram L U (e (generator system n v)) (e v) < 0
  have hg : 0 < gram L U (e v) (e v) := hpos v hv
  nlinarith [sq_nonneg ‖observation L U (e v) 1‖]

private lemma completeness_fails : ¬ (type_of% @OMA.S_arxiv_2303_04446.main) := by
  intro h
  obtain ⟨n, _, hn⟩ := h system (by norm_num [system])
    (by exact div_pos Real.pi_pos (by norm_num))
    (by exact (div_pos Real.pi_pos (by norm_num)).le) (by rfl) growing
  exact hn (feasible_all n)

end ReactionModel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2303_04446.main) :=
  ReactionModel.completeness_fails

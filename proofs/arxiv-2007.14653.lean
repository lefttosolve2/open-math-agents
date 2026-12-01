import OMAStatements.S_arxiv_2007_14653

open Filter Set Topology OMA.S_arxiv_2007_14653

namespace OMA.X_arxiv_2007_14653

private abbrev E := Vec 2 × Vec 1
private abbrev F := E × (Vec 1 × Vec 1)

private noncomputable def coordinate (i : Fin 2) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

private noncomputable def switchValue : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)

private noncomputable def singletonMap : ℝ →L[ℝ] Vec 1 :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ

private noncomputable def eqConstraint (v : E) : Vec 1 :=
  singletonMap ((coordinate 1 v)^2-(coordinate 0 v)^2)

private noncomputable def ineqConstraint : E →L[ℝ] Vec 1 :=
  singletonMap.comp (coordinate 1 - switchValue)

private noncomputable def switchConstraint : E →L[ℝ] Vec 1 :=
  singletonMap.comp (coordinate 0)

private noncomputable def exampleProblem : Problem 2 1 1 1 where
  decisionDomain := Set.univ
  switchDomain := Set.univ
  decisionOpen := isOpen_univ
  switchOpen := isOpen_univ
  switchSymmetric := by simp
  eqs := eqConstraint
  ineqs := ineqConstraint
  switches := switchConstraint
  eqsSmooth := by
    apply ContDiff.contDiffOn
    unfold eqConstraint
    fun_prop
  ineqsSmooth := ineqConstraint.contDiff.contDiffOn
  switchesSmooth := switchConstraint.contDiff.contDiffOn
  triangular := by
    intro a _ i j _
    change fderiv ℝ (⇑switchConstraint) a (0, Pi.single j 1) i = 0
    rw [switchConstraint.fderiv]
    rfl

private lemma eq_derivative : fderiv ℝ eqConstraint (0 : E) = 0 := by
  have h₁ := (coordinate 1).hasFDerivAt (x := (0 : E))
  have h₀ := (coordinate 0).hasFDerivAt (x := (0 : E))
  have h := singletonMap.hasFDerivAt.comp (0 : E) ((h₁.pow 2).sub (h₀.pow 2))
  have hd := h.fderiv
  norm_num [eqConstraint, Pi.sub_apply, Function.comp_def] at hd
  exact hd

private lemma abs_zero_vec : absVec (0 : Vec 1) = 0 := by
  funext i
  simp [absVec]

private lemma abs_dir_zero (v : Vec 1) : absDir 0 v = absVec v := by
  funext i
  simp [absDir,absVec]

private lemma feasible_iff (v : E) :
    v ∈ exampleProblem.feasible ↔
      (v.1 1)^2 = (v.1 0)^2 ∧ |v.2 0| ≤ v.1 1 ∧ v.2 0 = v.1 0 := by
  constructor
  · rintro ⟨_,_,he,hi,hs⟩
    have h₁ := congrFun he 0
    have h₂ := hi 0
    have h₃ := congrFun hs 0
    change (v.1 1)^2 - (v.1 0)^2 = 0 at h₁
    change 0 ≤ v.1 1 - |v.2 0| at h₂
    exact ⟨by linarith, by linarith, h₃.symm⟩
  · rintro ⟨he,hi,hs⟩
    refine ⟨Set.mem_univ _,Set.mem_univ _,?_,?_,?_⟩
    · funext j
      change (v.1 1)^2 - (v.1 0)^2 = 0
      linarith
    · intro j
      change 0 ≤ v.1 1 - |v.2 0|
      linarith
    · funext j
      fin_cases j
      exact hs.symm

private lemma linearized_iff (v : E) :
    v ∈ exampleProblem.linearized (0 : E) ↔ |v.2 0| ≤ v.1 1 ∧ v.2 0 = v.1 0 := by
  change (fderiv ℝ eqConstraint (0,absVec 0) (v.1,absDir 0 v.2) = 0 ∧
      (∀ i, ineqConstraint (0,absVec 0) i = 0 →
        0 ≤ fderiv ℝ (⇑ineqConstraint) (0,absVec 0) (v.1,absDir 0 v.2) i) ∧
      fderiv ℝ (⇑switchConstraint) (0,absVec 0) (v.1,absDir 0 v.2) = v.2) ↔ _
  rw [abs_zero_vec, abs_dir_zero, ineqConstraint.fderiv, switchConstraint.fderiv]
  have he : fderiv ℝ eqConstraint (0,0) = 0 := eq_derivative
  simp only [he, ContinuousLinearMap.zero_apply, true_and]
  constructor
  · rintro ⟨hi,hs⟩
    have h := hi 0 (by simp : ineqConstraint (0 : E) 0 = 0)
    change 0 ≤ v.1 1 - |v.2 0| at h
    exact ⟨by linarith,(congrFun hs 0).symm⟩
  · rintro ⟨hi,hs⟩
    refine ⟨fun j _ => ?_, ?_⟩
    · change 0 ≤ v.1 1 - |v.2 0|
      linarith
    · funext j
      fin_cases j
      exact hs.symm

private lemma tangent_subset :
    tangent exampleProblem.feasible (0 : E) ⊆ exampleProblem.linearized (0 : E) := by
  let C : Set E := {v | |v.2 0| ≤ v.1 1 ∧ v.2 0 = v.1 0}
  have hclosed : IsClosed C :=
    (isClosed_le (continuous_abs.comp switchValue.continuous) (coordinate 1).continuous).inter
      (isClosed_eq switchValue.continuous (coordinate 0).continuous)
  rintro v ⟨τ,q,hτ,_,_,hq,_,hlim⟩
  apply (linearized_iff v).mpr
  apply hclosed.mem_of_tendsto hlim
  apply Filter.Eventually.of_forall
  intro k
  obtain ⟨_,hi,he⟩ := (feasible_iff (q k)).mp (hq k)
  have ht : 0 ≤ (τ k)⁻¹ := inv_nonneg.mpr (hτ k).le
  simp only [C, mem_setOf_eq, sub_zero, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  rw [abs_mul,abs_of_nonneg ht,he]
  exact ⟨mul_le_mul_of_nonneg_left (he ▸ hi) ht,rfl⟩

private noncomputable def ray (s : ℝ) : E := (![s,1], ![s])

private lemma ray_tangent (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ray s ∈ tangent exampleProblem.feasible (0 : E) := by
  let τ (k : ℕ) := ((k : ℝ)+1)⁻¹
  have hτ (k) : 0 < τ k := by dsimp [τ]; positivity
  have hanti : StrictAnti τ := by
    intro i j hij
    dsimp [τ]
    apply inv_lt_inv₀ (by positivity) (by positivity) |>.mpr
    exact_mod_cast Nat.add_lt_add_right hij 1
  have hlim : Tendsto τ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  refine ⟨τ,fun k => τ k • ray s,hτ,hanti,hlim,?_,?_,?_⟩
  · intro k
    apply (feasible_iff _).mpr
    have h := (hτ k).le
    rcases hs with rfl | rfl <;>
      simp [ray, smul_eq_mul, abs_of_nonneg h, mul_neg, neg_sq]
  · simpa using hlim.smul_const (ray s)
  · simpa only [sub_zero, smul_smul, inv_mul_cancel₀ (hτ _).ne', one_smul] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => ray s) atTop (𝓝 (ray s)))

private lemma original_duals :
    positiveDual (tangent exampleProblem.feasible (0 : E)) =
      positiveDual (exampleProblem.linearized (0 : E)) := by
  ext ℓ
  constructor
  · intro h v hv
    obtain ⟨hi,he⟩ := (linearized_iff v).mp hv
    let a := (v.1 1+v.1 0)/2
    let b := (v.1 1-v.1 0)/2
    have ha : 0 ≤ a := by dsimp [a]; linarith [(abs_le.mp hi).1]
    have hb : 0 ≤ b := by dsimp [b]; linarith [(abs_le.mp hi).2]
    have hv' : v = a • ray 1 + b • ray (-1) := by
      apply Prod.ext
      · funext i
        fin_cases i <;> simp [ray,a,b,smul_eq_mul] <;> ring
      · funext i
        fin_cases i
        simp [ray,a,b,smul_eq_mul,he]
        ring
    change 0 ≤ ℓ v
    rw [hv', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h _ (ray_tangent _ (Or.inl rfl))))
      (mul_nonneg hb (h _ (ray_tangent _ (Or.inr rfl))))
  · intro h v hv
    exact h v (tangent_subset hv)

private lemma slack_zero (q : F) (hq : q ∈ exampleProblem.slackFeasible) : q.2.2 0 = 0 := by
  obtain ⟨hq,hs,_⟩ := hq
  obtain ⟨hEq,hLe,hSwitch⟩ := (feasible_iff q.1).mp hq
  have he := congrFun hs 0
  change q.1.1 1 - |q.1.2 0| = |q.2.2 0| at he
  have hnonneg := (abs_nonneg (q.1.2 0)).trans hLe
  have hY : q.1.1 1 = |q.1.2 0| := by
    apply (sq_eq_sq₀ hnonneg (abs_nonneg _)).mp
    rw [sq_abs,hEq,hSwitch]
  apply abs_eq_zero.mp
  linarith

private noncomputable def functional : F →ₗ[ℝ] ℝ :=
  -((LinearMap.proj 0).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)))

private lemma functional_tangent :
    functional ∈ positiveDual (tangent exampleProblem.slackFeasible (0 : F)) := by
  rintro v ⟨τ,q,_,_,_,hq,_,hlim⟩
  have hcont : Continuous fun q : F => q.2.2 0 :=
    (continuous_apply 0).comp continuous_snd.snd
  have hlimit := (hcont.continuousAt.tendsto (x := v)).comp hlim
  have hzero (k : ℕ) : (((τ k)⁻¹ • (q k - 0))).2.2 0 = 0 := by
    simp [smul_eq_mul, slack_zero _ (hq k)]
  change Tendsto (fun k => (((τ k)⁻¹ • (q k - 0))).2.2 0) atTop (𝓝 (v.2.2 0)) at hlimit
  have h' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (v.2.2 0)) :=
    hlimit.congr hzero
  have he := tendsto_nhds_unique h' tendsto_const_nhds
  change 0 ≤ -v.2.2 0
  simp [he]

end OMA.X_arxiv_2007_14653

open OMA.X_arxiv_2007_14653

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2007_14653.main) := by
  intro h
  have hzero : (0 : F) ∈ exampleProblem.slackFeasible := by
    refine ⟨(feasible_iff (0 : E)).mpr (by simp),?_,rfl⟩
    change ineqConstraint (0,absVec 0) = absVec 0
    rw [abs_zero_vec]
    exact ineqConstraint.map_zero
  have hd := h 2 1 1 1 exampleProblem (0 : F) hzero original_duals
  have hfun := hd ▸ functional_tangent
  let v : F := (ray 0, (![1], ![1]))
  have hv : v ∈ exampleProblem.slackLinearized (0 : F) := by
    refine ⟨(linearized_iff (ray 0)).mpr (by norm_num [ray]),rfl,?_⟩
    change fderiv ℝ (⇑ineqConstraint) (0,absVec 0) ((ray 0).1,absDir 0 (ray 0).2) =
      absDir 0 (![1] : Vec 1)
    rw [ineqConstraint.fderiv, abs_dir_zero, abs_dir_zero]
    funext i
    fin_cases i
    change (1 : ℝ) - |0| = |1|
    norm_num
  have hfalse := hfun v hv
  change (0 : ℝ) ≤ -1 at hfalse
  norm_num at hfalse

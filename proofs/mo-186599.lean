import OMAStatements.S_mo_186599

open Complex ComplexConjugate
open OMA.S_mo_186599

private theorem norm_coord (p : Circle × ℝ) : ‖coord p‖ = Real.exp p.2 := by
  simp [coord, Circle.norm_coe, Complex.norm_exp, Complex.mul_re]

private noncomputable def inverseCoord (z : Punctured) : Circle × ℝ :=
  let v := Real.log ‖(z : ℂ)‖
  (⟨(z : ℂ) / Complex.exp ((v : ℂ) * (1 + I)), by
      change (z : ℂ) / Complex.exp ((v : ℂ) * (1 + I)) ∈ Metric.sphere 0 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_exp]
      simp [Complex.mul_re, v, Real.exp_log (norm_pos_iff.mpr z.2), z.2]⟩, v)

private noncomputable def coordHomeo : Circle × ℝ ≃ₜ Punctured where
  toFun p := ⟨coord p, mul_ne_zero (Circle.coe_ne_zero _) (Complex.exp_ne_zero _)⟩
  invFun := inverseCoord
  left_inv p := by
    have hv : (inverseCoord ⟨coord p, mul_ne_zero (Circle.coe_ne_zero _) (exp_ne_zero _)⟩).2 =
        p.2 := by simp [inverseCoord, norm_coord]
    apply Prod.ext _ hv
    apply Circle.ext
    simp only [inverseCoord, Subtype.coe_mk]
    rw [norm_coord, Real.log_exp]
    simp [coord, exp_ne_zero]
  right_inv z := by
    apply Subtype.ext
    simp [inverseCoord, coord]
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold coord
    fun_prop
  continuous_invFun := by
    have hn : ∀ z : Punctured, ‖(z : ℂ)‖ ≠ 0 :=
      fun z => norm_ne_zero_iff.mpr z.2
    have hl : Continuous (fun z : Punctured => Real.log ‖(z : ℂ)‖) :=
      continuous_subtype_val.norm.log hn
    refine (Continuous.subtype_mk ?_ _).prodMk hl
    change Continuous (fun z : Punctured =>
      (z : ℂ) / exp ((Real.log ‖(z : ℂ)‖ : ℝ) * (1 + I)))
    exact continuous_subtype_val.div (by fun_prop) (fun _ => exp_ne_zero _)

private noncomputable def shearLinear : ℂ →L[ℝ] ℂ :=
  -(ContinuousLinearMap.id ℝ ℂ) + (2 * I : ℂ) • (ofRealCLM.comp reCLM)

private theorem scalar_obstruction :
    ¬ DifferentiableAt ℂ (fun z : ℂ => exp (shearLinear z)) 0 := by
  intro h
  have hexp := (Complex.hasDerivAt_exp (0 : ℂ)).hasFDerivAt.restrictScalars ℝ
  have hexpAt : shearLinear 0 = 0 := map_zero _
  have hh := HasFDerivAt.comp 0 (hexpAt.symm ▸ hexp) shearLinear.hasFDerivAt
  have hm : ((ContinuousLinearMap.toSpanSingleton ℂ (1 : ℂ)).restrictScalars ℝ).comp
      shearLinear = shearLinear := by
    apply ContinuousLinearMap.ext
    intro z
    simp
  rw [hexpAt, exp_zero, hm] at hh
  have he := hh.unique (h.hasFDerivAt.restrictScalars ℝ)
  have hi : shearLinear I = fderiv ℂ (fun z : ℂ => exp (shearLinear z)) 0 I :=
    congrArg (fun A : ℂ →L[ℝ] ℂ => A I) he
  have h1 : shearLinear 1 = fderiv ℂ (fun z : ℂ => exp (shearLinear z)) 0 1 :=
    congrArg (fun A : ℂ →L[ℝ] ℂ => A 1) he
  have hmul := (fderiv ℂ (fun z : ℂ => exp (shearLinear z)) 0).map_smul I (1 : ℂ)
  simp only [smul_eq_mul, mul_one] at hmul
  rw [← hi, ← h1] at hmul
  have him := congrArg Complex.re hmul
  norm_num [shearLinear, Complex.mul_re] at him

theorem OMA.solution : type_of% @OMA.S_mo_186599.main := by
  refine ⟨⟨Homeomorph.piCongrRight (fun _ => coordHomeo), fun _ _ => rfl⟩, ?_⟩
  rintro ⟨F, hF, hdiff⟩
  let p (z : ℂ) : TorusCotangent := fun i =>
    if i = 0 then (Circle.exp (z.im - z.re), z.re) else (1, 0)
  have hp (z : ℂ) : (fun i => coord (p z i)) =
      fun i => if i = 0 then exp z else 1 := by
    funext i
    by_cases hi : i = 0
    · simp only [p, hi, if_true, coord, Circle.coe_exp, ← Complex.exp_add]
      congr 1
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    · simp [p, hi, coord]
  have hf (z : ℂ) : conj (F (fun i => if i = 0 then exp z else 1) 0) =
      exp (shearLinear z) := by
    rw [← hp, hF]
    simp only [fiberNegation, p, if_pos rfl, coord, Circle.coe_exp, ← Complex.exp_add,
      ← Complex.exp_conj]
    congr 1
    apply Complex.ext
    · simp [shearLinear, Complex.mul_re, Complex.mul_im]
    · simp [shearLinear, Complex.mul_re, Complex.mul_im]
      ring
  apply scalar_obstruction
  rw [← funext hf]
  have hd : DifferentiableAt ℂ (fun z : ℂ => fun i : Fin 3 =>
      if i = 0 then exp z else 1) 0 := by
    rw [differentiableAt_pi]
    intro i
    by_cases hi : i = 0 <;> simp [hi, Complex.differentiable_exp.differentiableAt]
  have houter : DifferentiableAt ℂ (fun z i => conj (F z i))
      (fun i : Fin 3 => if i = 0 then exp 0 else 1) := by simpa using hdiff
  exact differentiableAt_pi.mp (houter.comp 0 hd) (0 : Fin 3)

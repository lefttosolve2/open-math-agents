import OMAStatements.S_mo_363035

open ContinuousAlternatingMap
open scoped ContDiff

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363035.main) := by
  intro h
  let f (z : ℂ) : ℂ := (Real.sin (z.re ^ 2) : ℂ)
  let α (z : ℂ) := constOfIsEmpty ℝ ℂ (Fin 0) (f z)
  have hf : ContDiff ℝ ∞ f := by
    apply Complex.ofRealCLM.contDiff.comp
    change ContDiff ℝ ∞ (fun z : ℂ => Real.sin (z.re ^ 2))
    exact (Real.contDiff_sin.comp (Complex.reCLM.contDiff.pow 2))
  have hα : ContDiff ℝ ∞ α :=
    (constOfIsEmptyLIE ℝ ℂ ℂ (Fin 0)).toContinuousLinearEquiv.contDiff.comp hf
  have hbd : ∃ C : ℝ, ∀ z, ‖α z‖ ≤ C := by
    refine ⟨1, fun z => ?_⟩
    change ‖constOfIsEmpty ℝ ℂ (Fin 0) (f z)‖ ≤ 1
    rw [norm_constOfIsEmpty]
    change ‖(Real.sin (z.re ^ 2) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  obtain ⟨C, hC⟩ := h ℂ 0 α hα hbd
  have h₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have derivative (z : ℂ) :
      fderiv ℝ f z 1 = (Real.cos (z.re ^ 2) * (2 * z.re) : ℝ) := by
    have hd : HasDerivAt (fun x : ℝ => Real.sin (x ^ 2))
        (Real.cos (z.re ^ 2) * (2 * z.re)) z.re := by
      simpa [mul_comm] using ((hasDerivAt_id z.re).pow 2).sin
    have hc := Complex.ofRealCLM.hasFDerivAt.comp z (hd.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt)
    change HasFDerivAt f _ z at hc
    rw [hc.fderiv]
    simp
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2 / (8 * Real.pi))
  let s := Real.sqrt ((n : ℝ) * (2 * Real.pi))
  have hs : s ^ 2 = (n : ℝ) * (2 * Real.pi) := Real.sq_sqrt (by positivity)
  have hcos : Real.cos (s ^ 2) = 1 := by rw [hs, Real.cos_nat_mul_two_pi]
  have hval : fderiv ℝ f (s : ℂ) 1 = ((2 * s : ℝ) : ℂ) := by
    rw [derivative]
    simp [hcos]
  have hb := (extDeriv α (s : ℂ)).le_opNorm (fun _ : Fin 1 => (1 : ℂ))
  have hb' : ‖fderiv ℝ f (s : ℂ) 1‖ ≤ C := by
    have hh : ‖(extDeriv α (s : ℂ)) (fun _ : Fin 1 => 1)‖ ≤ ‖extDeriv α (s : ℂ)‖ := by
      simpa using hb
    have he : (extDeriv α (s : ℂ)) (fun _ : Fin 1 => 1) = fderiv ℝ f (s : ℂ) 1 := by
      rw [show extDeriv α (s : ℂ) =
        .ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (fderiv ℝ f (s : ℂ)) from extDeriv_constOfIsEmpty f _]
      rfl
    rw [he] at hh
    exact hh.trans (hC (s : ℂ))
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : 0 ≤ 2 * s := mul_nonneg (by norm_num) hs₀
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs₂] at hb'
  have hg := (div_lt_iff₀ (show 0 < 8 * Real.pi by positivity)).mp hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ C + 2 * s by positivity)]

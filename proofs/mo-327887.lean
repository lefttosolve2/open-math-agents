import OMAStatements.S_mo_327887

namespace OMA.P_mo_327887

open OMA.S_mo_327887

/-- Shows `y ↦ exp (-|1 - y| / 4) + exp (-|1 + y| / 4)` is not differentiable at `y = 1`
because the second summand is smooth at `1` while the first has left derivative `1 / 4`
and right derivative `-1 / 4`. -/
theorem solution_main : type_of% @OMA.S_mo_327887.main := by
  intro hdisp
  let f : ℝ → ℝ := fun y => Real.exp (-|1 - y| / 4)
  let g : ℝ → ℝ := fun y => Real.exp (-|1 + y| / 4)
  have hg_smooth :
      HasDerivAt (fun y : ℝ => Real.exp (-(1 + y) / 4))
        (Real.exp (-(1 + 1) / 4) * (-(0 + 1) / 4)) 1 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(1 + 1) / 4)).comp 1
      ((((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add (hasDerivAt_id 1)).neg).div_const 4)
  have hg_eq : g =ᶠ[nhds (1 : ℝ)] fun y : ℝ => Real.exp (-(1 + y) / 4) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with y hy
    have hnonneg : 0 ≤ 1 + y := by linarith [Set.mem_Ioi.mp hy]
    simp [g, abs_of_nonneg hnonneg]
  have hg : DifferentiableAt ℝ g 1 :=
    hg_smooth.differentiableAt.congr_of_eventuallyEq hg_eq
  have hf : DifferentiableAt ℝ f 1 := by
    have hsub : f = fun y => displayed y - g y := by
      funext y
      simp [f, displayed, g]
    rw [hsub]
    exact hdisp.sub hg
  have hd : HasDerivAt f (deriv f 1) 1 := hf.hasDerivAt
  have hL_smooth :
      HasDerivAt (fun y : ℝ => Real.exp (-(1 - y) / 4)) (1 / 4 : ℝ) 1 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(1 - 1) / 4)).comp 1
      ((((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 1)).neg).div_const 4)
  have hL_f : HasDerivWithinAt f (1 / 4 : ℝ) (Set.Iic 1) 1 := by
    refine hL_smooth.hasDerivWithinAt.congr ?_ ?_
    · intro y hy
      have hnonneg : 0 ≤ 1 - y := sub_nonneg.mpr (Set.mem_Iic.mp hy)
      simp [f, abs_of_nonneg hnonneg]
    · simp [f]
  have hR_smooth :
      HasDerivAt (fun y : ℝ => Real.exp (-(y - 1) / 4)) (-1 / 4 : ℝ) 1 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(1 - 1) / 4)).comp 1
      ((((hasDerivAt_id (1 : ℝ)).sub (hasDerivAt_const 1 (1 : ℝ))).neg).div_const 4)
  have hR_f : HasDerivWithinAt f (-1 / 4 : ℝ) (Set.Ici 1) 1 := by
    refine hR_smooth.hasDerivWithinAt.congr ?_ ?_
    · intro y hy
      have hnonpos : 1 - y ≤ 0 := sub_nonpos.mpr (Set.mem_Ici.mp hy)
      have habs : |1 - y| = y - 1 := by
        rw [abs_of_nonpos hnonpos]
        ring
      simp [f, habs]
    · simp [f]
  have h1 : deriv f 1 = 1 / 4 :=
    (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv (Set.Iic 1) hd.hasDerivWithinAt hL_f
  have h2 : deriv f 1 = -1 / 4 :=
    (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv (Set.Ici 1) hd.hasDerivWithinAt hR_f
  linarith

end OMA.P_mo_327887

theorem OMA.solution : type_of% @OMA.S_mo_327887.main :=
  OMA.P_mo_327887.solution_main

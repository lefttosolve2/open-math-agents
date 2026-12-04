import OMAStatements.S_mo_327887

namespace OMA.P_mo_327887

open OMA.S_mo_327887 Filter Topology

theorem solution : ¬ DifferentiableAt ℝ displayed 1 := by
  intro hd
  let g2 : ℝ → ℝ := fun y => Real.exp (-(1 + y) / 4)
  have hg2 : HasDerivAt g2 (-(1 / 4) * Real.exp (-(1 + 1) / 4)) 1 := by
    have hlin : HasDerivAt (fun y : ℝ => -(1 + y) / 4) (-(1 / 4)) 1 := by
      have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 1 := (hasDerivAt_id (1 : ℝ)).const_add 1
      exact (h1.neg.div_const 4).congr_deriv (by ring)
    exact hlin.exp.congr_deriv (by ring)
  have h1_diff : DifferentiableAt ℝ (fun y => Real.exp (-|1 - y| / 4)) 1 := by
    have hsub : DifferentiableAt ℝ (fun y => displayed y - g2 y) 1 :=
      hd.sub hg2.differentiableAt
    have heq : (fun y => displayed y - g2 y) =ᶠ[𝓝 1] (fun y => Real.exp (-|1 - y| / 4)) := by
      filter_upwards [eventually_gt_nhds (by norm_num : (-1 : ℝ) < 1)] with y hy
      dsimp [displayed, g2]
      rw [abs_of_pos (by linarith : 0 < 1 + y)]
      ring
    exact hsub.congr_of_eventuallyEq heq.symm
  let L := deriv (fun y => Real.exp (-|1 - y| / 4)) 1
  have hL : HasDerivAt (fun y => Real.exp (-|1 - y| / 4)) L 1 := h1_diff.hasDerivAt
  have hright : HasDerivWithinAt (fun y : ℝ => Real.exp (-|1 - y| / 4)) (-(1 / 4)) (Set.Ici 1) 1 := by
    have hlin : HasDerivAt (fun y : ℝ => (1 - y) / 4) (-(1 / 4)) 1 := by
      have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) 1 := (hasDerivAt_id (1 : ℝ)).const_sub 1
      exact (h1.div_const 4).congr_deriv (by ring)
    have hexp : HasDerivAt (fun y : ℝ => Real.exp ((1 - y) / 4)) (-(1 / 4)) 1 :=
      hlin.exp.congr_deriv (by norm_num)
    refine hexp.hasDerivWithinAt.congr (fun y hy => ?_) (by norm_num)
    have hle : 1 - y ≤ 0 := by linarith [Set.mem_Ici.mp hy]
    rw [abs_of_nonpos hle, neg_neg]
  have hleft : HasDerivWithinAt (fun y : ℝ => Real.exp (-|1 - y| / 4)) (1 / 4) (Set.Iic 1) 1 := by
    have hlin : HasDerivAt (fun y : ℝ => -(1 - y) / 4) (1 / 4) 1 := by
      have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) 1 := (hasDerivAt_id (1 : ℝ)).const_sub 1
      exact (h1.neg.div_const 4).congr_deriv (by ring)
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(1 - y) / 4)) (1 / 4) 1 :=
      hlin.exp.congr_deriv (by norm_num)
    refine hexp.hasDerivWithinAt.congr (fun y hy => ?_) (by norm_num)
    have hge : 0 ≤ 1 - y := by linarith [Set.mem_Iic.mp hy]
    rw [abs_of_nonneg hge]
  have hEqR : L = -(1 / 4) :=
    UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 1) hL.hasDerivWithinAt hright
  have hEqL : L = 1 / 4 :=
    UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iic 1) hL.hasDerivWithinAt hleft
  linarith

end OMA.P_mo_327887

theorem OMA.solution : type_of% @OMA.S_mo_327887.main := OMA.P_mo_327887.solution

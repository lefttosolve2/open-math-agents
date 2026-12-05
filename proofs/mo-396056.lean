import OMAStatements.S_mo_396056

theorem OMA.solution : type_of% @OMA.S_mo_396056.main := by
  intro ε hε
  refine ⟨ε / 2, by linarith, by linarith, ?_⟩
  intro x hx1 _
  have hxne : x ≠ 0 := by
    intro h0; subst h0; simp at hx1; linarith
  rcases lt_or_gt_of_ne hxne with hlt | hgt
  · have hev : (fun y : ℝ => |y|) =ᶠ[nhds x] (fun y : ℝ => -y) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
      exact abs_of_neg hy
    have hd : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    rw [hev.deriv_eq, hd.deriv]
    norm_num
  · have hev : (fun y : ℝ => |y|) =ᶠ[nhds x] (fun y : ℝ => y) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
      exact abs_of_pos hy
    have hd : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    rw [hev.deriv_eq, hd.deriv]
    norm_num

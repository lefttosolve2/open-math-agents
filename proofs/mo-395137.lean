import OMAStatements.S_mo_395137

theorem OMA.solution : type_of% @OMA.S_mo_395137.main := by
  intro u h1 _ hg hh hpos heq
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hEq : Set.EqOn (fun t => -deriv (fun x => deriv (fun y => u t y) x) 0)
      (fun t => Real.exp (2 * deriv (fun s => u s 0) t)) (Set.Ioo 0 1) := by
    intro t ht
    have hp := hpos t ht 0 h0
    have he := heq t ht 0 h0
    simp only
    rw [he, Real.exp_log hp]
  have hcl := hEq.closure hh.neg ((continuous_const.mul hg).rexp)
  rw [closure_Ioo zero_ne_one] at hcl
  have key := hcl (Set.right_mem_Icc.mpr zero_le_one)
  simp only at key
  have hd1 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, deriv (fun y => u 1 y) x = 0 := by
    intro x hx
    have hev : (fun y => u 1 y) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact h1 y hy
    rw [hev.deriv_eq, deriv_const]
  have hev2 : (fun x => deriv (fun y => u 1 y) x) =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds h0.1 h0.2] with y hy
    exact hd1 y hy
  rw [hev2.deriv_eq, deriv_const] at key
  have := Real.exp_pos (2 * deriv (fun s => u s 0) 1)
  linarith

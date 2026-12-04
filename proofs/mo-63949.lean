import OMAStatements.S_mo_63949

-- Problem: mo-63949
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_63949.main := by
  intro p x h
  have d1 : ∀ᶠ y in nhds x, deriv (fun z : ℝ => |z - p|) y = (fun _ => (1:ℝ)) y := by
    filter_upwards [lt_mem_nhds h] with y hy
    have ev' : ∀ᶠ w in nhds y, (fun z : ℝ => |z - p|) w = (fun z : ℝ => z - p) w := by
      filter_upwards [lt_mem_nhds hy] with w hw
      show |w - p| = w - p
      rw [abs_of_pos (by linarith)]
    rw [Filter.EventuallyEq.deriv_eq ev']; simp
  refine ⟨?_, ?_⟩
  · have h1 := d1.self_of_nhds; simpa using h1
  · rw [Filter.EventuallyEq.deriv_eq d1]; simp

import OMAStatements.S_mo_408565

-- Problem: mo-408565
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_408565.main := by
  have key : ∀ r, OMA.S_mo_408565.V r = max (min r 1) 0 := by
    intro r
    unfold OMA.S_mo_408565.V
    have e : {x : ℝ | x ∈ Set.Ioo 0 1 ∧ x < r} = Set.Ioo 0 (min r 1) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_Ioo, lt_min_iff]
      tauto
    rw [e, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal']
  refine ⟨key, ?_⟩
  intro hd
  obtain ⟨d, h⟩ : ∃ d, HasDerivAt OMA.S_mo_408565.V d 0 := ⟨_, hd.hasDerivAt⟩
  have hl : HasDerivWithinAt (fun t : ℝ => t) d (Set.Icc 0 1) 0 :=
    (h.hasDerivWithinAt).congr
      (fun t ht => by rw [key t, min_eq_left ht.2, max_eq_left ht.1])
      (by rw [key 0]; simp)
  have hr : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) d (Set.Icc (-1) 0) 0 :=
    (h.hasDerivWithinAt).congr
      (fun t ht => by
        rw [key t, min_eq_left (by linarith [ht.2]), max_eq_right ht.2])
      (by rw [key 0]; simp)
  have e1 : d = 1 :=
    UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc (by norm_num) 0 (by simp)) hl
      (hasDerivWithinAt_id 0 _)
  have e2 : d = 0 :=
    UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc (by norm_num) 0 (by simp)) hr
      (hasDerivWithinAt_const 0 _ 0)
  linarith

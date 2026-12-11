import OMAStatements.S_mo_408793

theorem OMA.solution : type_of% @OMA.S_mo_408793.main := by
  intro p q _ hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hset :
      {x : ℝ | 0 ≤ x ∧ 0 ≤ (p : ℝ) - (q : ℝ) * x} =
        Set.Icc 0 ((p : ℝ) / q) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, sub_nonneg, le_div_iff₀ hq', mul_comm _ (q : ℝ)]
  rw [hset, Real.volume_Icc, sub_zero]

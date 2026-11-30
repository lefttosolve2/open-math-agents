import OMAStatements.S_mo_392342

theorem OMA.solution : type_of% @OMA.S_mo_392342.main := by
  intro h
  have := h 1 {0} Bornology.isBounded_singleton (Set.singleton_nonempty _) (fun _ _ => 2)
    (fun _ => (LipschitzWith.const 2).weaken zero_le_one) id (fun _ hx => hx) monotoneOn_id (convexOn_id (convex_Ici 0))
  simp only [ciSup_unique, Set.default_coe_singleton, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, abs_zero, id] at this
  have h2 : ∀ ε : Fin 1 → Bool, |∑ i, (if ε i then (1 : ℝ) else -1) * 2| = 2 := by
    intro ε
    simp only [Fin.sum_univ_one]
    split_ifs <;> norm_num
  simp only [h2] at this
  norm_num at this

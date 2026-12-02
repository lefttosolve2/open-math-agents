import OMAStatements.S_mo_43201

theorem OMA.solution : type_of% @OMA.S_mo_43201.main := by
  intro G A _ _ f hf
  have anti2 : ∀ g1 g2 h : G, f (g1 + g2) h - f h (g1 + g2) =
      (f g1 h - f h g1) + (f g2 h - f h g2) := by
    intro g1 g2 h
    have h1 := hf g1 g2 h
    have h2 := hf g1 h g2
    have h3 := hf h g1 g2
    rw [add_comm h g2] at h2
    rw [add_comm h g1] at h3
    rw [← sub_eq_zero]
    have key : f (g1 + g2) h - f h (g1 + g2) - ((f g1 h - f h g1) + (f g2 h - f h g2)) =
        -((f g1 (g2 + h) + f g2 h) - (f (g1 + g2) h + f g1 g2)) +
        ((f g1 (g2 + h) + f h g2) - (f (g1 + h) g2 + f g1 h)) -
        ((f h (g1 + g2) + f g1 g2) - (f (g1 + h) g2 + f h g1)) := by abel
    rw [key, h1, h2, h3]
    simp
  refine ⟨fun g => sub_self _, anti2, fun g h1 h2 => ?_⟩
  have := anti2 h1 h2 g
  rw [← neg_sub (f (h1 + h2) g) (f g (h1 + h2)), this]
  abel

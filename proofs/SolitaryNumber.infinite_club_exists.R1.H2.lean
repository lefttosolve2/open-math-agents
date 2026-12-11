import OMAReductions.R_SolitaryNumber_infinite_club_exists_R1

theorem OMA.solution : OMA.R_SolitaryNumber_infinite_club_exists_R1.H2 := by
  intro a b hb hinf hfin
  apply hinf
  refine Set.Finite.of_finite_image (f := fun k => b * k) ?_ ?_
  · refine hfin.subset ?_
    rintro _ ⟨k, ⟨hkpos, hksig⟩, rfl⟩
    refine ⟨Nat.mul_pos hb hkpos, ?_⟩
    rw [hksig, Nat.mul_assoc, Nat.mul_comm k b]
  · intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left hb hxy

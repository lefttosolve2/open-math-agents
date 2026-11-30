import OMAStatements.S_oeis_a185657

theorem OMA.solution : type_of% @OMA.S_oeis_a185657.main := by
  rintro n ⟨-, h, -⟩
  rw [← ZMod.natCast_eq_zero_iff] at h
  push_cast at h
  rw [← ZMod.val_natCast]
  generalize (n : ZMod 43) = a at h ⊢
  revert a; decide

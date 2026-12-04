import OMAStatements.S_mo_65664
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_65664.main := by
  intro n
  constructor
  · intro h
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares m
    exact ⟨a, b, c, d, by rw [← h]; push_cast; ring⟩
  · rintro ⟨a, b, c, d, rfl⟩; positivity

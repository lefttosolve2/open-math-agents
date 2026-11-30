import OMAStatements.S_mo_225732
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225732.main := by
  intro n g
  constructor
  · rintro ⟨h0, h1⟩ i
    exact ⟨h0 i, by simpa using h1 {i} (by simp)⟩
  · intro h
    refine ⟨fun i => (h i).1, fun S hS => ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]
      simp
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      simpa using (h a).2

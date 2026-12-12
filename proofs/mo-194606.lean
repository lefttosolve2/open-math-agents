import OMAStatements.S_mo_194606
import Mathlib

lemma c41 : Nat.count Nat.Prime 41 = 12 := by
  rw [Nat.count_eq_card_filter_range]
  decide

lemma n12 : Nat.nth Nat.Prime 12 = 41 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 41) (by norm_num)
  rw [c41] at h
  exact h

lemma big : 13 ^ 13 < primorial 41 := by
  unfold primorial
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194606.main) := by
  intro h
  have := h 13 (by norm_num)
  rw [show 13 - 1 = 12 from rfl, n12] at this
  exact absurd this (not_le.mpr big)

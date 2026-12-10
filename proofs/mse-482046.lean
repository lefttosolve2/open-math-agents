import OMAStatements.S_mse_482046
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_482046.main := by
  intro G _ _ H h
  have hd := Subgroup.card_subgroup_dvd_card H
  have hp : 0 < Nat.card G := Nat.card_pos
  have hq : 0 < Nat.card H := Nat.card_pos
  rw [h] at hd hq
  generalize Nat.card G = n at hd hq hp ⊢
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hd hq
  have h1 : m ∣ 1 := (Nat.dvd_add_right (dvd_refl m)).mp hd
  have := Nat.dvd_one.mp h1
  omega

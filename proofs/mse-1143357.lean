import OMAStatements.S_mse_1143357
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1143357.main := by
  intro G _ _ S hS
  have h1 : Nat.card S ≤ Nat.card (Subgroup.closure S) := Nat.card_mono (Set.toFinite _) Subgroup.subset_closure
  obtain ⟨k, hk⟩ := Subgroup.card_subgroup_dvd_card (Subgroup.closure S)
  have hpos : 0 < Nat.card G := Nat.card_pos
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with h | h | h
  · rw [h, mul_zero] at hk
    omega
  · rw [h, mul_one] at hk
    exact Subgroup.eq_top_of_card_eq _ hk.symm
  · nlinarith

import OMAStatements.S_mo_418736
import Mathlib

open OMA.S_mo_418736

private theorem three_halves_mem {A : Type} [Ring A] [Algebra ℂ A] (n : A → ℝ)
    (hn : IsUnitalAlgNorm n) : n (((3:ℂ)/2) • (1:A) - 1) < 1 := by
  have : ((3:ℂ)/2) • (1:A) - 1 = ((1:ℂ)/2) • (1:A) := by
    rw [show ((3:ℂ)/2) = (1:ℂ)/2 + 1 by norm_num, add_smul, one_smul]; abel
  rw [this, hn.2.2.1, hn.2.2.2.2]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_418736.main := by
  intro A _ _ n₁ n₂ h₁ h₂ H
  obtain ⟨α, hα, -, hle⟩ := H _ (three_halves_mem n₁ h₁) (three_halves_mem n₂ h₂)
  have h0 : ((3:ℂ)/2 - α) • (1:A) = 0 := by rw [sub_smul, hα, sub_self]
  have := (h₁.1 _).2 h0
  rw [h₁.2.2.1, h₁.2.2.2.2, mul_one, norm_eq_zero, sub_eq_zero] at this
  rw [← this] at hle
  norm_num at hle

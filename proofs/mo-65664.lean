import OMAStatements.S_mo_65664
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_65664.main := by
  intro n
  constructor
  · intro hn
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n.toNat
    refine ⟨a, b, c, d, ?_⟩
    have h2 : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℤ) = n := by
      rw [h]
      exact Int.toNat_of_nonneg hn
    exact_mod_cast h2.symm
  · rintro ⟨a, b, c, d, rfl⟩
    positivity

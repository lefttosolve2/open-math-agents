import OMAStatements.S_mo_380524
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380524.main := by
  intro G _ a b ha hb hab h4
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha' : a⁻¹ = a := by
    rw [inv_eq_iff_mul_eq_one, ← sq, ha]
  have hb' : b⁻¹ = b := by
    rw [inv_eq_iff_mul_eq_one, ← sq, hb]
  have key : orderOf (a * b) = 2 ^ (1 + 1) := by
    apply orderOf_eq_prime_pow
    · intro h2
      apply hab
      have h2' : (a * b) * (a * b) = 1 := by rw [← sq]; simpa using h2
      have : a * b = (a * b)⁻¹ := eq_inv_of_mul_eq_one_left h2'
      rw [this, mul_inv_rev, ha', hb']
    · simpa using h4
  rw [key]
  norm_num

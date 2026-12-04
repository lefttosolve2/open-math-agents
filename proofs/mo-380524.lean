import OMAStatements.S_mo_380524
import Mathlib

-- Two non-commuting involutions with (ab)^4 = 1: the product has order exactly 4.
-- If (ab)^2 = 1 then ab = b^-1 a^-1 = ba, contradiction; then orderOf_eq_prime_pow.

theorem OMA.solution : type_of% @OMA.S_mo_380524.main := by
  intro G _ a b ha hb hne h4
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha' : a⁻¹ = a := by
    rw [inv_eq_iff_mul_eq_one, ← sq, ha]
  have hb' : b⁻¹ = b := by
    rw [inv_eq_iff_mul_eq_one, ← sq, hb]
  have h2 : ¬ (a * b) ^ 2 ^ 1 = 1 := by
    intro h
    apply hne
    rw [pow_one, sq] at h
    have h3 : a * b = (a * b)⁻¹ := eq_inv_of_mul_eq_one_left h
    rw [mul_inv_rev, ha', hb'] at h3
    exact h3
  have := orderOf_eq_prime_pow (p := 2) (n := 1) h2 (by simpa using h4)
  simpa using this

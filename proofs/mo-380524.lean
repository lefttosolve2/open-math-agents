import OMAStatements.S_mo_380524
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380524.main := by
  intro G _ a b ha hb hab h4
  have hd : orderOf (a*b) ∣ 2^2 := orderOf_dvd_of_pow_eq_one (by simpa using h4)
  rcases (Nat.dvd_prime_pow Nat.prime_two).1 hd with ⟨k, hk, hk'⟩
  interval_cases k
  · exfalso; apply hab
    have : a * b = 1 := by simpa using hk'
    have hb' : b = a⁻¹ := eq_inv_of_mul_eq_one_right this
    subst hb'; simp
  · exfalso; apply hab
    have h2 : (a*b)^2 = 1 := by have := pow_orderOf_eq_one (a*b); rw [hk'] at this; simpa using this
    have ha' : a⁻¹ = a := by rw [inv_eq_iff_mul_eq_one, ← sq, ha]
    have hb' : b⁻¹ = b := by rw [inv_eq_iff_mul_eq_one, ← sq, hb]
    have : a * b = (a*b)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← sq, h2]
    rw [this, mul_inv_rev, ha', hb']
  · simpa using hk'

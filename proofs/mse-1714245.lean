import OMAStatements.S_mse_1714245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1714245.main := by
  intro G _ a b h1 h2 hb
  have ha : a⁻¹ = a := by
    rw [inv_eq_iff_mul_eq_one, ← sq, h2]
  have c2 : a * b ^ 2 * a = b ^ 3 := by
    rw [h1, mul_assoc, ← sq, h2, mul_one]
  have hφ : ∀ g : G, MulAut.conj a g = a * g * a := fun g => by rw [MulAut.conj_apply, ha]
  have e2 : (MulAut.conj a b) ^ 2 = b ^ 3 := by
    rw [← map_pow, hφ, c2]
  have e3 : (MulAut.conj a b) ^ 3 = b ^ 2 := by
    rw [← map_pow, hφ, ← c2]
    have e : a * (a * b ^ 2 * a) * a = a * a * b ^ 2 * (a * a) := by simp only [mul_assoc]
    rw [e, ← sq, h2, one_mul, mul_one]
  have e6a : (MulAut.conj a b) ^ 6 = b ^ 9 := by
    calc (MulAut.conj a b) ^ 6 = ((MulAut.conj a b) ^ 2) ^ 3 := by rw [← pow_mul]
      _ = b ^ 9 := by rw [e2, ← pow_mul]
  have e6b : (MulAut.conj a b) ^ 6 = b ^ 4 := by
    calc (MulAut.conj a b) ^ 6 = ((MulAut.conj a b) ^ 3) ^ 2 := by rw [← pow_mul]
      _ = b ^ 4 := by rw [e3, ← pow_mul]
  have h54 : b ^ 9 = b ^ 4 := e6a.symm.trans e6b
  have h5 : b ^ 5 = 1 := by
    have h : b ^ 4 * b ^ 5 = b ^ 4 * 1 := by
      rw [mul_one, ← pow_add]
      exact h54
    exact mul_left_cancel h
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact orderOf_eq_prime h5 hb

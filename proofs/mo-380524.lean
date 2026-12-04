import OMAStatements.S_mo_380524
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380524.main := by
  intro G _ a b ha hb hab h4
  have ha' : a * a = 1 := by rw [← pow_two]; exact ha
  have hb' : b * b = 1 := by rw [← pow_two]; exact hb
  have hnot : ¬ (a * b) ^ 2 ^ 1 = 1 := by
    intro h
    apply hab
    have h2 : a * b * (a * b) = 1 := by
      rw [← pow_two]
      rw [pow_one] at h
      exact h
    calc a * b = a * (a * b * (a * b)) * b := by rw [h2, mul_one]
      _ = (a * a) * (b * a) * (b * b) := by simp only [mul_assoc]
      _ = b * a := by rw [ha', hb', one_mul, mul_one]
  have h22 : (2 : ℕ) ^ (1 + 1) = 4 := by norm_num
  have hfin : (a * b) ^ 2 ^ (1 + 1) = 1 := by rw [h22]; exact h4
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have key := orderOf_eq_prime_pow hnot hfin
  rw [key, h22]

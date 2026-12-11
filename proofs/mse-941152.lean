import OMAStatements.S_mse_941152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_941152.main := by
  intro a b ha hb
  refine ⟨Nat.gcdB a b, Nat.gcdA a b, ?_⟩
  have h1 := Nat.gcd_eq_gcd_ab a b
  have h2 := Nat.gcd_mul_lcm a b
  have hl : (Nat.lcm a b : ℚ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos ha hb).ne'
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have h1q : (((Nat.gcd a b : ℕ) : ℤ) : ℚ) = (((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b : ℤ) : ℚ) := by
    rw [h1]
  push_cast at h1q
  have h2q : (Nat.gcd a b : ℚ) * Nat.lcm a b = a * b := by exact_mod_cast h2
  rw [div_add_div _ _ ha' hb', div_eq_div_iff hl (mul_ne_zero ha' hb')]
  linear_combination (-1 : ℚ) * h2q + (Nat.lcm a b : ℚ) * h1q

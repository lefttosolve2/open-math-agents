import OMAStatements.S_mse_3788477
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3788477.main := by
  intro a b c ha hab hbc hd h hg
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  have hc : c = a + 2 * d := by omega
  subst hc
  have h' : ((a : ℤ)) ^ 2 + ((a : ℤ) + d) ^ 2 = ((a : ℤ) + 2 * d) ^ 2 := by exact_mod_cast h
  have hz : ((a : ℤ) - 3 * d) * ((a : ℤ) + d) = 0 := by linear_combination h'
  have ha3 : a = 3 * d := by
    rcases mul_eq_zero.mp hz with h1 | h1
    · have : (a : ℤ) = 3 * d := by linarith
      exact_mod_cast this
    · have : (a : ℤ) + d = 0 := h1
      omega
  subst ha3
  rw [show 3 * d + d = 4 * d by ring, show 3 * d + 2 * d = 5 * d by ring] at hg
  rw [Nat.gcd_mul_right, Nat.gcd_mul_right] at hg
  norm_num at hg
  subst hg
  norm_num

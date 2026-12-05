import OMAStatements.S_mo_151747
import Mathlib

/-!
# Proof of MathOverflow 151747

Direct algebraic verification of the terminating `a = -2` case of Kummer's quadratic
transformation in `OMA.S_mo_151747.main`: expanding the 3-term and 5-term sums,
clearing the nonzero denominators `c, c + 1, c + 2, c + 3` (`c = b - 3 / 2`), and
comparing the resulting polynomials in `b` and `x`.
-/

namespace OMA.P_mo_151747

open OMA.S_mo_151747

private lemma rising_zero (a : ℂ) : rising a 0 = 1 := by
  simp [rising]

private lemma rising_succ (a : ℂ) (n : ℕ) : rising a (n + 1) = rising a n * (a + n) := by
  simp [rising, Finset.prod_range_succ]

private lemma rising_one (a : ℂ) : rising a 1 = a := by
  simp [rising_succ, rising_zero]

private lemma rising_two (a : ℂ) : rising a 2 = a * (a + 1) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, rising_succ, rising_one]
  push_cast
  ring

private lemma rising_three (a : ℂ) : rising a 3 = a * (a + 1) * (a + 2) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, rising_succ, rising_two]
  push_cast
  ring

private lemma rising_four (a : ℂ) : rising a 4 = a * (a + 1) * (a + 2) * (a + 3) := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, rising_succ, rising_three]
  push_cast
  ring

private lemma main_proof : ∀ (b x : ℂ), let c := b - 3/2
    c ≠ 0 → c+1 ≠ 0 → c+2 ≠ 0 → c+3 ≠ 0 →
    trunc (-2) b c (4*x*(1-x)) 3 = trunc (-4) (2*b) c x 5 := by
  intro b x c hc0 hc1 hc2 hc3
  have hc_def : c = b - 3 / 2 := rfl
  simp only [trunc, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    rising_zero, rising_one, rising_two, rising_three, rising_four,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two]
  norm_num [Nat.factorial] at *
  field_simp [hc0, hc1, hc2, hc3]
  rw [hc_def]
  ring

end OMA.P_mo_151747

/-- Affirmative proof of `OMA.S_mo_151747.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_151747.main := OMA.P_mo_151747.main_proof

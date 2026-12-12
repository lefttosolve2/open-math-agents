import OMAStatements.S_mo_335960
import Mathlib

open OMA.S_mo_335960 in
theorem OMA.helper335960 (n x F : ℝ) (hn : 0 ≤ n) (hx : 2 ≤ x) (hF : 0 < F) :
    1 / F * ((n + 4 - (n+2)/x) - 1) / ((n+1) * (n + 4 - (n+2)/x) + 1 - (n+1))
      = 1 / ((n+2) * F) + 1/((n+2)*F) * (x-1) / ((n+2)*x + 1 - (n+2)) := by
  have hx0 : x ≠ 0 := by positivity
  have h4 : (n+2)*x-(n+1) ≠ 0 := by nlinarith
  have h5 : n+2 ≠ 0 := by positivity
  have e1 : (n+1)*(n+4-(n+2)/x)+1-(n+1) = (n+2)*((n+2)*x-(n+1))/x := by
    field_simp; ring
  have e2 : (n+4-(n+2)/x)-1 = ((n+3)*x-(n+2))/x := by
    field_simp; ring
  have e3 : (n+2)*x+1-(n+2) = (n+2)*x-(n+1) := by ring
  rw [e1, e2, e3]
  field_simp
  linear_combination inv_mul_cancel₀ h4

open OMA.S_mo_335960 in
theorem OMA.solution : type_of% @OMA.S_mo_335960.main := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : x ≠ 0 := by positivity
    simp [fraction, partialSum, Finset.sum_range_succ]
    field_simp
    ring
  | succ n ih =>
    intro x hx
    have hx0 : 0 < x := by linarith
    have hn : (0:ℝ) ≤ n := by positivity
    have hy : 2 ≤ (n : ℝ) + 4 - ((n : ℝ) + 2) / x := by
      have : ((n:ℝ)+2)/x ≤ ((n:ℝ)+2)/2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hx
      linarith
    show fraction n ((n : ℝ)+4-((n : ℝ)+2)/x) = _
    rw [ih _ hy]
    have hF : (0:ℝ) < ((n+1).factorial : ℝ) := by positivity
    have key := OMA.helper335960 (n:ℝ) x ((n+1).factorial : ℝ) hn hx hF
    rw [partialSum, partialSum, Finset.sum_range_succ _ (n+1+1), Nat.factorial_succ (n+1)]
    push_cast at key ⊢
    linear_combination key

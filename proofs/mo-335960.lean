import OMAStatements.S_mo_335960
import Mathlib

open OMA.S_mo_335960

theorem OMA.solution : type_of% @OMA.S_mo_335960.main := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    simp only [fraction, partialSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    field_simp
    ring
  | succ n ih =>
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    set y : ℝ := (n : ℝ) + 4 - ((n : ℝ) + 2) / x with hy
    have hy2 : 2 ≤ y := by
      have : ((n : ℝ) + 2) / x ≤ ((n : ℝ) + 2) / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hx
      linarith
    have hrec : fraction (n + 1) x = fraction n y := rfl
    rw [hrec, ih y hy2]
    have hS : partialSum (n + 1 + 1) =
        partialSum (n + 1) + 1 / ((n + 1 + 1).factorial : ℝ) := by
      simp only [partialSum]
      rw [Finset.sum_range_succ _ (n + 1 + 1)]
    rw [hS]
    have hf : ((n + 1 + 1).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hf]
    have hA : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
    have hD1 : ((n + 1 : ℕ) : ℝ) * y + 1 - ((n + 1 : ℕ) : ℝ) ≠ 0 := by
      push_cast; nlinarith
    have hD3 : ((n : ℝ) + 2) * (((n : ℝ) + 2) * x - ((n : ℝ) + 1)) ≠ 0 := by
      have : 0 < ((n : ℝ) + 2) * x - ((n : ℝ) + 1) := by nlinarith
      positivity
    have key : (y - 1) / (((n + 1 : ℕ) : ℝ) * y + 1 - ((n + 1 : ℕ) : ℝ)) =
        (((n : ℝ) + 3) * x - ((n : ℝ) + 2)) /
          (((n : ℝ) + 2) * (((n : ℝ) + 2) * x - ((n : ℝ) + 1))) := by
      rw [div_eq_div_iff hD1 hD3, hy]
      push_cast
      field_simp
      ring
    rw [mul_div_assoc, key]
    have hD2 : ((n + 1 + 1 : ℕ) : ℝ) * x + 1 - ((n + 1 + 1 : ℕ) : ℝ) ≠ 0 := by
      push_cast; nlinarith
    have hD2' : ((n + 1 + 1 : ℕ) : ℝ) * x + 1 - ((n + 1 + 1 : ℕ) : ℝ) =
        ((n : ℝ) + 2) * x - ((n : ℝ) + 1) := by push_cast; ring
    rw [hD2']
    have hD4 : ((n : ℝ) + 2) * x - ((n : ℝ) + 1) ≠ 0 := by rw [← hD2']; exact hD2
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hA' : ((n + 1).factorial : ℝ) ≠ 0 := hA.ne'
    field_simp
    have hinv : ((n : ℝ) * x + 2 * x - n - 1) * ((n : ℝ) * x + 2 * x - n - 1)⁻¹ = 1 :=
      mul_inv_cancel₀ (by intro h; apply hD4; linarith)
    linear_combination hinv

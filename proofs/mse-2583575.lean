import OMAStatements.S_mse_2583575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2583575.main := by
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ k ∈ Finset.range n, (1 : ℝ) / ((n : ℝ) + (k : ℝ) + 1) < Real.log ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) - Real.log ((n : ℝ) + (k : ℝ)) := by
    intro k _
    rw [show (n : ℝ) + ((k + 1 : ℕ) : ℝ) = (n : ℝ) + k + 1 by rw [Nat.cast_add, Nat.cast_one]; ring]
    have hp : (0 : ℝ) < (n : ℝ) + k := by positivity
    have hq : (0 : ℝ) < (n : ℝ) + k + 1 := by positivity
    have hne1 : ((n : ℝ) + k) / ((n : ℝ) + k + 1) ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq (ne_of_gt hq)]
      intro h
      linarith
    have h1 := Real.log_lt_sub_one_of_pos (div_pos hp hq) hne1
    rw [Real.log_div (ne_of_gt hp) (ne_of_gt hq)] at h1
    have e : ((n : ℝ) + k) / ((n : ℝ) + k + 1) - 1 = -(1 / ((n : ℝ) + k + 1)) := by
      rw [div_sub_one (ne_of_gt hq)]
      ring
    linarith
  have hs := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) key
  have tel : ∑ i ∈ Finset.range n, (Real.log ((n : ℝ) + ((i + 1 : ℕ) : ℝ)) - Real.log ((n : ℝ) + (i : ℝ))) = Real.log ((n : ℝ) + (n : ℝ)) - Real.log ((n : ℝ) + ((0 : ℕ) : ℝ)) :=
    Finset.sum_range_sub (fun k : ℕ => Real.log ((n : ℝ) + (k : ℝ))) n
  rw [tel] at hs
  have l2 : Real.log ((n : ℝ) + (n : ℝ)) - Real.log ((n : ℝ) + ((0 : ℕ) : ℝ)) = Real.log 2 := by
    rw [Nat.cast_zero, add_zero, ← Real.log_div (ne_of_gt (by linarith : (0 : ℝ) < n + n)) (ne_of_gt hn')]
    rw [← two_mul, mul_div_assoc, div_self (ne_of_gt hn'), mul_one]
  exact lt_of_lt_of_eq hs l2

import OMAStatements.S_mse_2605841
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2605841.main := by
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ i ∈ Finset.range n, Real.log ((n : ℝ) + (i + 1 : ℕ)) - Real.log ((n : ℝ) + (i : ℕ)) ≤ 1 / ((n : ℝ) + i) := by
    intro i _
    have hpos : (0 : ℝ) < n + i := by
      have := (Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℝ))
      linarith
    have hne := hpos.ne'
    rw [← Real.log_div (by positivity : ((n : ℝ) + (i + 1 : ℕ)) ≠ 0) hne]
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (n : ℝ) + (i + 1 : ℕ)) hpos)
    have e : ((n : ℝ) + (i + 1 : ℕ)) / (n + i) - 1 = 1 / (n + i) := by
      push_cast
      field_simp <;> ring
    linarith
  have tele : ∑ i ∈ Finset.range n, (Real.log ((n : ℝ) + (i + 1 : ℕ)) - Real.log ((n : ℝ) + (i : ℕ))) = Real.log ((n : ℝ) + (n : ℕ)) - Real.log ((n : ℝ) + (0 : ℕ)) :=
    Finset.sum_range_sub (fun i : ℕ => Real.log ((n : ℝ) + (i : ℕ))) n
  have hsum := Finset.sum_le_sum key
  have e2 : Real.log ((n : ℝ) + (n : ℕ)) - Real.log ((n : ℝ) + (0 : ℕ)) = Real.log 2 := by
    have h2n : (n : ℝ) + (n : ℕ) = 2 * n := by ring
    have h0n : (n : ℝ) + ((0 : ℕ) : ℝ) = n := by simp
    rw [h2n, h0n, Real.log_mul (by norm_num) hn'.ne']
    ring
  linarith

import OMAStatements.S_mse_4618813
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4618813.main := by
  intro h
  have hsq : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  have hb : ∀ n : ℕ, 1 / (3 * (n : ℝ)) ≤ (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2) / (n : ℝ) ^ 4 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [hsq n, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hn' 2, pow_pos hn' 3, pow_pos hn' 4]
  have hs : Summable (fun n : ℕ => 1 / (3 * (n : ℝ))) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hb h
  apply Real.not_summable_one_div_natCast
  refine (hs.mul_left 3).congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    first
    | (field_simp; done)
    | (field_simp; ring)

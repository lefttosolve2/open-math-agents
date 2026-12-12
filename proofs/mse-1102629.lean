import OMAStatements.S_mse_1102629
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1102629.main := by
  intro a x ha hx1 hrec hex
  obtain ⟨L, hL⟩ := hex
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < x n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [hx1]; exact ha
    | succ m hm ih =>
      rw [hrec m hm]
      have := one_div_pos.mpr ih
      linarith
  have hsq : ∀ n : ℕ, 1 ≤ n → 2 * ((n : ℝ) - 1) ≤ x n ^ 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      push_cast
      nlinarith [sq_nonneg (x 1)]
    | succ m hm ih =>
      rw [hrec m hm]
      have hm0 := hpos m hm
      have h1 : x m * (1 / x m) = 1 := mul_one_div_cancel hm0.ne.symm
      push_cast
      nlinarith [sq_nonneg (1 / x m), h1]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL 1 one_pos
  obtain ⟨M, hM⟩ := exists_nat_gt ((|L| + 1) ^ 2 / 2 + 1)
  obtain ⟨n, hn1, hnN, hnM⟩ : ∃ n : ℕ, 1 ≤ n ∧ N ≤ n ∧ M ≤ n := ⟨N + M + 1, by omega, by omega, by omega⟩
  have hd := hN n hnN
  rw [Real.dist_eq] at hd
  have hb : |x n| < |L| + 1 := by
    have := abs_sub_abs_le_abs_sub (x n) L
    linarith
  have hb2 : |x n| ^ 2 < (|L| + 1) ^ 2 := by nlinarith [abs_nonneg (x n)]
  rw [sq_abs] at hb2
  have hsqn := hsq n hn1
  have hMn : (M : ℝ) ≤ n := by exact_mod_cast hnM
  linarith

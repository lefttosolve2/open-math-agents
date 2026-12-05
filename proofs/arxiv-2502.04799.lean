import OMAStatements.S_arxiv_2502_04799
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_04799.main := by
  intro a b k ha hb hratio hk
  have ha_pos : 0 < a := by linarith
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hla0 : Real.log a ≠ 0 := ne_of_gt hla
  have hlocal : ∀ j, Real.log (Real.log (a * b j / b (j + 1))) ≤
      Real.log (a * b j / b (j + 1)) / Real.log a - 1 + Real.log (Real.log a) := by
    intro j
    have hratio' : 2 ≤ a * b j / b (j + 1) := by
      apply (le_div_iff₀ (hb _)).2
      linarith [hratio j]
    have hlogx : 0 < Real.log (a * b j / b (j + 1)) :=
      Real.log_pos (lt_of_lt_of_le (by norm_num) hratio')
    have hy : 0 < Real.log (a * b j / b (j + 1)) / Real.log a := div_pos hlogx hla
    have hbasic := Real.log_le_sub_one_of_pos hy
    rw [Real.log_div (ne_of_gt hlogx) hla0] at hbasic
    linarith
  have hprod : ∀ n, ∏ j ∈ Finset.range n, (a * b j / b (j + 1)) = a ^ n * b 0 / b n := by
    intro n
    induction n with
    | zero => simp [ne_of_gt (hb 0)]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      field_simp [ne_of_gt (hb n), ne_of_gt (hb (n+1))]
      ring
  have hsum : ∑ j ∈ Finset.range k, Real.log (a * b j / b (j + 1)) =
      Real.log (a ^ k * b 0 / b k) := by
    rw [← Real.log_prod]
    · rw [hprod k]
    · intro j hj
      have : 0 < a * b j / b (j + 1) := by simp_all
      exact ne_of_gt this
  have hsumal : ∑ j ∈ Finset.range k, (Real.log (a * b j / b (j + 1)) / Real.log a - 1 + Real.log (Real.log a)) =
      (∑ j ∈ Finset.range k, Real.log (a * b j / b (j + 1))) / Real.log a - (k : ℝ) + (k : ℝ) * Real.log (Real.log a) := by
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_div]
    simp
  calc
    ∑ j ∈ Finset.range k, Real.log (Real.log (a * b j / b (j + 1))) ≤
        ∑ j ∈ Finset.range k, (Real.log (a * b j / b (j + 1)) / Real.log a - 1 + Real.log (Real.log a)) :=
      Finset.sum_le_sum (fun j hj => hlocal j)
    _ = _ := hsumal
    _ = (Real.log (b 0 / b k)) / Real.log a + (k : ℝ) * Real.log (Real.log a) := by
      rw [hsum]
      have ha0 : a ≠ 0 := ne_of_gt ha_pos
      have hb0 : b 0 ≠ 0 := ne_of_gt (hb 0)
      have hbk : b k ≠ 0 := ne_of_gt (hb k)
      rw [Real.log_div (mul_ne_zero (pow_ne_zero k ha0) hb0) hbk,
        Real.log_mul (pow_ne_zero k ha0) hb0, Real.log_pow]
      rw [Real.log_div hb0 hbk]
      field_simp
      grind

import OMAStatements.S_arxiv_2502_04799
open Finset Real

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_04799.main := by
  intro a b k ha hb hstep _
  have ha_pos : 0 < a := by linarith
  have hloga_pos : 0 < log a := log_pos (by linarith)
  have hloga_ne : log a ≠ 0 := ne_of_gt hloga_pos
  have hterm : ∀ j,
      log (log (a * b j / b (j + 1))) ≤
        (log (b j) - log (b (j + 1))) / log a + log (log a) := by
    intro j
    have hbj : 0 < b j := hb j
    have hbj1 : 0 < b (j + 1) := hb (j + 1)
    have hrat_ge : 2 ≤ a * b j / b (j + 1) := by
      rw [le_div_iff₀ hbj1]
      exact hstep j
    have hlog_pos : 0 < log (a * b j / b (j + 1)) := log_pos (by linarith)
    have hlog_eq : log (a * b j / b (j + 1)) =
        log a + (log (b j) - log (b (j + 1))) := by
      rw [log_div (ne_of_gt (mul_pos ha_pos hbj)) (ne_of_gt hbj1),
        log_mul (ne_of_gt ha_pos) (ne_of_gt hbj)]
      ring
    have hdiv_pos : 0 < log (a * b j / b (j + 1)) / log a :=
      div_pos hlog_pos hloga_pos
    have hle := log_le_sub_one_of_pos hdiv_pos
    rw [log_div (ne_of_gt hlog_pos) hloga_ne] at hle
    have hrhs : log (a * b j / b (j + 1)) / log a - 1 =
        (log (b j) - log (b (j + 1))) / log a := by
      rw [hlog_eq, add_div, div_self hloga_ne]
      ring
    linarith
  have hsum : ∑ j ∈ range k, log (log (a * b j / b (j + 1))) ≤
      ∑ j ∈ range k,
        ((log (b j) - log (b (j + 1))) / log a + log (log a)) :=
    sum_le_sum fun j _ ↦ hterm j
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← sum_div, sum_range_sub' (fun j ↦ log (b j)) k,
    ← log_div (ne_of_gt (hb 0)) (ne_of_gt (hb k))] at hsum
  exact hsum

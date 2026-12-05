import OMAStatements.S_arxiv_2502_04799
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_04799.main := by
  intro a b k ha hb hab hk
  have hL : 0 < Real.log a := Real.log_pos (by linarith)
  have ha0 : (0 : ℝ) < a := by linarith
  have hterm : ∀ j, Real.log (Real.log (a * b j / b (j + 1))) ≤
      Real.log (Real.log a) + (Real.log (b j) - Real.log (b (j + 1))) / Real.log a := by
    intro j
    have hbj := hb j
    have hbj1 := hb (j + 1)
    have hx : 2 ≤ a * b j / b (j + 1) := by
      rw [le_div_iff₀ hbj1]; exact hab j
    have hu : 0 < Real.log (a * b j / b (j + 1)) := Real.log_pos (by linarith)
    have hlog : Real.log (a * b j / b (j + 1)) =
        Real.log a + Real.log (b j) - Real.log (b (j + 1)) := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu hL)
    rw [Real.log_div hu.ne' hL.ne'] at h1
    have h2 : Real.log (a * b j / b (j + 1)) / Real.log a - 1 =
        (Real.log (b j) - Real.log (b (j + 1))) / Real.log a := by
      rw [hlog]; field_simp; ring
    linarith
  calc ∑ j ∈ Finset.range k, Real.log (Real.log (a * b j / b (j + 1)))
      ≤ ∑ j ∈ Finset.range k, (Real.log (Real.log a) +
          (Real.log (b j) - Real.log (b (j + 1))) / Real.log a) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = Real.log (b 0 / b k) / Real.log a + (k : ℝ) * Real.log (Real.log a) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_range_sub', Finset.sum_const,
          Finset.card_range, Real.log_div (hb 0).ne' (hb k).ne', nsmul_eq_mul]
        ring

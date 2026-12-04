import OMAStatements.S_arxiv_2502_04799
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_04799.main := by
  intro a b k ha hb hab _
  have hL : 0 < Real.log a := Real.log_pos (by linarith)
  have hj : ∀ j, Real.log (Real.log (a * b j / b (j + 1))) ≤
      Real.log (Real.log a) + (Real.log (b j) - Real.log (b (j + 1))) / Real.log a := by
    intro j
    have hbj := hb j
    have hbj1 := hb (j + 1)
    have hr : 2 ≤ a * b j / b (j + 1) := by
      rw [le_div_iff₀ hbj1]; linarith [hab j]
    have hlogr : Real.log (a * b j / b (j + 1)) = Real.log a + Real.log (b j) - Real.log (b (j + 1)) := by
      rw [Real.log_div (by positivity) hbj1.ne', Real.log_mul (by linarith) hbj.ne']
    have hpos : 0 < Real.log (a * b j / b (j + 1)) := Real.log_pos (by linarith)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hpos hL)
    rw [Real.log_div hpos.ne' hL.ne'] at h1
    have h2 : Real.log (a * b j / b (j + 1)) / Real.log a - 1 =
        (Real.log (b j) - Real.log (b (j + 1))) / Real.log a := by
      rw [hlogr]; field_simp; ring
    linarith
  calc (∑ j ∈ Finset.range k, Real.log (Real.log (a * b j / b (j + 1))))
      ≤ ∑ j ∈ Finset.range k, (Real.log (Real.log a) +
          (Real.log (b j) - Real.log (b (j + 1))) / Real.log a) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = (k : ℝ) * Real.log (Real.log a) +
          (∑ j ∈ Finset.range k, (Real.log (b j) - Real.log (b (j + 1)))) / Real.log a := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div]; simp
    _ = _ := by
        rw [Finset.sum_range_sub', Real.log_div (hb 0).ne' (hb k).ne']
        ring

import OMAStatements.S_arxiv_2502_04799
import Mathlib

/-!
Termwise, with x = a * b j / b (j+1) ≥ 2 and y = log x / log a > 0,
log (log x) = log (log a) + log y ≤ log (log a) + y - 1, and
y - 1 = (log (b j) - log (b (j+1))) / log a. Summing, the second part telescopes.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_04799.main := by
  intro a b k ha hb h _
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have key : ∀ j, Real.log (Real.log (a * b j / b (j + 1))) ≤
      Real.log (Real.log a) + (Real.log (b j) - Real.log (b (j + 1))) / Real.log a := by
    intro j
    have h0 := hb j
    have h1 := hb (j + 1)
    have hx : 2 ≤ a * b j / b (j + 1) := by
      rw [le_div_iff₀ h1]
      linarith [h j]
    have hlx : Real.log (a * b j / b (j + 1)) =
        Real.log a + Real.log (b j) - Real.log (b (j + 1)) := by
      rw [Real.log_div (by positivity) h1.ne', Real.log_mul (by linarith) h0.ne']
    have hl2 : 0 < Real.log (a * b j / b (j + 1)) := Real.log_pos (by linarith)
    have hy : 0 < Real.log (a * b j / b (j + 1)) / Real.log a := div_pos hl2 hla
    have he : Real.log (a * b j / b (j + 1)) =
        Real.log a * (Real.log (a * b j / b (j + 1)) / Real.log a) := by
      field_simp
    have hle := Real.log_le_sub_one_of_pos hy
    have hy1 : Real.log (a * b j / b (j + 1)) / Real.log a - 1 =
        (Real.log (b j) - Real.log (b (j + 1))) / Real.log a := by
      rw [hlx]
      field_simp
      ring
    rw [he, Real.log_mul hla.ne' hy.ne']
    linarith
  calc (∑ j ∈ Finset.range k, Real.log (Real.log (a * b j / b (j + 1))))
      ≤ ∑ j ∈ Finset.range k, (Real.log (Real.log a) +
          (Real.log (b j) - Real.log (b (j + 1))) / Real.log a) :=
        Finset.sum_le_sum fun j _ => key j
    _ = (k : ℝ) * Real.log (Real.log a) + (Real.log (b 0) - Real.log (b k)) / Real.log a := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div,
          Finset.sum_range_sub' (fun i => Real.log (b i))]
        simp
    _ = (Real.log (b 0 / b k)) / Real.log a + (k : ℝ) * Real.log (Real.log a) := by
        rw [Real.log_div (hb 0).ne' (hb k).ne']
        ring

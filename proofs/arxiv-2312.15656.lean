import OMAStatements.S_arxiv_2312_15656
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_15656.main) := by
  intro h
  have key := h 10 (fun n => 10 * (n : ℝ)) (fun _ => 0) (fun _ => 1) (by norm_num)
    (fun n _ => ⟨by positivity, le_refl _, zero_le_one⟩)
    (fun n => by
      show (10 * ((n + 1 : ℕ) : ℝ) - 10 * (n : ℝ)) / 10 ≤ 0 * (10 * (n : ℝ)) + 1
      push_cast
      ring_nf
      norm_num) 1 le_rfl
  norm_num at key

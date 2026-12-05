import OMAStatements.S_arxiv_1911_08742
import Mathlib

open OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_08742.main) := by
  intro h
  have hh := h 3 1 3 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by exact Or.inr ⟨by norm_num, by norm_num⟩)
  have hz := hh 3 (by norm_num)
  obtain ⟨x, y, hx, hy, hxy⟩ := hz
  have hdiv : (3 : ℤ) ∣ 1 * (3 * x + 1) + 2 * (3 * y + 1) := by
    use x + 2 * y + 1
    ring
  exact hxy hdiv

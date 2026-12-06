import OMAStatements.S_arxiv_1911_08742
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_08742.main) := by
  intro h
  obtain ⟨x, y, -, -, h3⟩ := h 3 1 3 1 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨by decide, by decide⟩) 3 Nat.prime_three
  exact h3 ⟨x + 2 * y + 1, by push_cast; ring⟩

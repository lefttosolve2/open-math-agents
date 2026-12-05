import OMAStatements.S_arxiv_1801_04214
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_04214.main) := fun h => by
  have h1 := (h 3 2 2 0 1 (by norm_num) (by norm_num) Int.prime_two.squarefree).mpr
    ⟨0, 0, by norm_num, by norm_num⟩
  rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff, Zsqrtd.norm_def] at h1
  norm_num at h1

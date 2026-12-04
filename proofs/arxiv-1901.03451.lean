import OMAStatements.S_arxiv_1901_03451
import Mathlib

-- Proof against a statement another account has sent (pull request 142498); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1901_03451.main)`.

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03451.main := by
  intro e hd hp hin hA hB
  have b2 := hB 2 (by decide)
  have b3 := hB 3 (by decide)
  have b6 := hB 6 (by decide)
  have i2 := hin 2
  have i3 := hin 3
  have i6 := hin 6
  simp only [Fin.sum_univ_seven] at i2 i3 i6
  have p23 := hp 2 3 (by decide)
  have p26 := hp 2 6 (by decide)
  have p36 := hp 3 6 (by decide)
  have d2 := hd 2
  have d3 := hd 3
  have d6 := hd 6
  simp [Finset.sum_insert]
  omega

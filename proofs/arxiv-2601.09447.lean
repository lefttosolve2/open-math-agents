import OMAStatements.S_arxiv_2601_09447
import Mathlib

-- Proof: the explicit flip sequences of length 37 and 40 from the paper (Section on n = 24, 26)
-- sort the burnt stacks; this is checked by kernel evaluation.

namespace OMA.P2601_09447
open OMA.S_arxiv_2601_09447

def seq24 : List ℕ := [24, 10, 12, 20, 5, 15, 5, 8, 19, 17, 5, 10, 14, 7, 22, 17, 6, 13, 10,
  21, 23, 18, 11, 20, 6, 18, 24, 9, 7, 19, 5, 16, 23, 9, 15, 11, 18]

def seq26 : List ℕ := [26, 12, 8, 25, 10, 14, 26, 21, 18, 13, 8, 24, 9, 12, 8, 22, 4, 7, 23,
  19, 25, 11, 23, 16, 6, 11, 13, 9, 6, 22, 10, 14, 12, 18, 15, 24, 7, 14, 18, 21]

set_option maxRecDepth 100000 in
theorem sorts24 : applyFlips (burntId 24) seq24 = sortedStack 24 := by decide

set_option maxRecDepth 100000 in
theorem sorts26 : applyFlips (burntId 26) seq26 = sortedStack 26 := by decide

end OMA.P2601_09447

open OMA.S_arxiv_2601_09447 OMA.P2601_09447 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_09447.main := by
  refine ⟨Nat.sInf_le ⟨seq24, rfl, by decide, sorts24⟩,
    Nat.sInf_le ⟨seq26, rfl, by decide, sorts26⟩⟩

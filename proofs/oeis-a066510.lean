import OMAStatements.S_oeis_a066510
import Mathlib

namespace OMA.P_oeis_a066510
open OMA.S_oeis_a066510

lemma hdiff : IsDifferenceOfPowers 530 := by
  refine ⟨-23, -1, 2, 3, by norm_num, by norm_num, ?_⟩
  norm_num

lemma hmem : (530 : ℕ) ∈ terms := by
  norm_num [terms]

end OMA.P_oeis_a066510

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a066510.main) := by
  intro h
  have hh := h 530 (by norm_num)
  have := (hh.mp OMA.P_oeis_a066510.hdiff)
  exact this OMA.P_oeis_a066510.hmem

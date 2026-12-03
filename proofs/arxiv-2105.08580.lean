import OMAStatements.S_arxiv_2105_08580
import Mathlib

private lemma H1_eq :
    OMA.S_arxiv_2105_08580.H 3 ![[2], [1], [1, 1]] ![0, 1, 2] =
      {-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} := by
  decide +kernel

private lemma H2_eq :
    OMA.S_arxiv_2105_08580.H 2 ![[3, 1], [2, 1, 1]] ![0, 2] =
      {-2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5} := by
  decide +kernel

private lemma mem_H1_bounds :
    ∀ x ∈ ({-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} : Multiset ℤ),
      x ≠ 0 ∧ x.natAbs ≤ 3 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_08580.main := by
  refine ⟨H1_eq, ?_, ?_, ?_, ?_, H2_eq, ?_, ?_⟩
  · rw [H1_eq]; decide +kernel
  · rw [H1_eq]; decide +kernel
  · rw [H1_eq]; decide +kernel
  · intro e he
    rw [H1_eq, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro x hx hdvd
    obtain ⟨hne, hle⟩ := mem_H1_bounds x hx
    have hdle : e.natAbs ≤ x.natAbs := Int.natAbs_le_of_dvd_ne_zero hdvd hne
    omega
  · rw [H2_eq]; decide +kernel
  · rw [H2_eq]; decide +kernel

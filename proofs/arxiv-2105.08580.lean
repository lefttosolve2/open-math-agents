import OMAStatements.S_arxiv_2105_08580

/-!
# Proof of the worked examples in Chlouveraki–Jacon (arXiv:2105.08580)

Both multiset identities for the charged hook lengths `H 3 ![[2], [1], [1, 1]] ![0, 1, 2]`
and `H 2 ![[3, 1], [2, 1, 1]] ![0, 2]` and all finite membership/count/divisibility
properties follow by direct computation in the Lean kernel, and non-divisibility by `e > 3`
follows from `e.natAbs ≤ h.natAbs ≤ 3` for nonzero elements `h` in the first multiset.
-/

namespace OMA.P_arxiv_2105_08580

open OMA.S_arxiv_2105_08580

private lemma multiset1_eq :
    H 3 ![[2], [1], [1, 1]] ![0, 1, 2] =
      ({-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} : Multiset ℤ) := by
  rw [H, Fin.sum_univ_three]
  simp_rw [Fin.sum_univ_three]
  decide

private lemma multiset2_eq :
    H 2 ![[3, 1], [2, 1, 1]] ![0, 2] =
      ({-2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5} : Multiset ℤ) := by
  rw [H, Fin.sum_univ_two]
  simp_rw [Fin.sum_univ_two]
  decide

end OMA.P_arxiv_2105_08580

open OMA.S_arxiv_2105_08580 OMA.P_arxiv_2105_08580

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_08580.main := by
  refine ⟨multiset1_eq, ?_, ?_, ?_, ?_, multiset2_eq, ?_, ?_⟩
  · rw [multiset1_eq]
    decide
  · rw [multiset1_eq]
    decide
  · rw [multiset1_eq]
    decide
  · intro e he
    rw [multiset1_eq, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro h hh hdvd
    have hmem : h = -2 ∨ h = -1 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by
      simpa [Multiset.mem_cons, Multiset.mem_singleton] using hh
    have hle : e.natAbs ≤ h.natAbs := by
      refine Nat.le_of_dvd ?_ (Int.natAbs_dvd_natAbs.mpr hdvd)
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;> decide
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega
  · rw [multiset2_eq]
    decide
  · rw [multiset2_eq]
    decide

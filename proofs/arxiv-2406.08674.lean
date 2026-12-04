import OMAStatements.S_arxiv_2406_08674
import Mathlib

namespace OMA.P_arxiv_2406_08674

open OMA.S_arxiv_2406_08674

theorem solution : type_of% @OMA.S_arxiv_2406_08674.main := by
  intro V _ _ internalEdges externalDegree
  have hsum_count : ∀ m : Multiset V, (∑ v : V, m.count v) = m.card := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.count_cons, Multiset.card_cons, Finset.sum_add_distrib, ih]
      have h1 : (∑ v : V, if v = a then 1 else 0) = 1 := by simp
      rw [h1]
  have hint : (∑ v : V, internalDegree internalEdges v) = 2 * internalEdges.card := by
    unfold internalDegree
    rw [hsum_count, Multiset.card_add, Multiset.card_map, Multiset.card_map]
    ring
  have hintR : (∑ v : V, (internalDegree internalEdges v : ℝ)) = 2 * (internalEdges.card : ℝ) := by
    exact_mod_cast hint
  rw [← Finset.mul_sum]
  congr 1
  simp only [Nat.cast_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hintR]
  ring

end OMA.P_arxiv_2406_08674

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_08674.main :=
  OMA.P_arxiv_2406_08674.solution

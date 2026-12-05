import OMAStatements.S_arxiv_2406_08674
import Mathlib

/-!
Summing the internal degrees over all vertices counts every endpoint of every internal edge
once, so the sum is twice the number of internal edges. The rest is linearity of the sum.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_08674.main := by
  intro V _ _ E ext
  have hdeg : ∑ v, OMA.S_arxiv_2406_08674.internalDegree E v = 2 * E.card := by
    unfold OMA.S_arxiv_2406_08674.internalDegree
    rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a), Multiset.card_add,
      Multiset.card_map, Multiset.card_map]
    ring
  have hdegR : ∑ v, (OMA.S_arxiv_2406_08674.internalDegree E v : ℝ) = 2 * (E.card : ℝ) := by
    exact_mod_cast hdeg
  rw [← Finset.mul_sum]
  congr 1
  simp only [Nat.cast_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [hdegR]
  ring

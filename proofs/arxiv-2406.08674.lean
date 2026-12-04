import OMAStatements.S_arxiv_2406_08674
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_08674.main := by
  intro V _ _ E ext
  have hsum : (∑ v, (OMA.S_arxiv_2406_08674.internalDegree E v : ℝ)) = 2 * (E.card : ℝ) := by
    have : (∑ v, OMA.S_arxiv_2406_08674.internalDegree E v) = 2 * E.card := by
      unfold OMA.S_arxiv_2406_08674.internalDegree
      rw [Multiset.sum_count_eq_card (by simp)]
      simp; ring
    exact_mod_cast this
  simp only [Nat.cast_add, mul_sub, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]
  ring

import OMAStatements.S_arxiv_2406_08674
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_08674.main := by
  intro V _ _ internalEdges externalDegree
  have key : ∑ v : V, OMA.S_arxiv_2406_08674.internalDegree internalEdges v
      = 2 * internalEdges.card := by
    unfold OMA.S_arxiv_2406_08674.internalDegree
    rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a)]
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_map]
    ring
  have hk : (∑ v : V, (OMA.S_arxiv_2406_08674.internalDegree internalEdges v : ℝ))
      = 2 * (internalEdges.card : ℝ) := by
    exact_mod_cast key
  have h : ∀ v : V, (Real.pi / 3) *
      (6 - ((externalDegree v + OMA.S_arxiv_2406_08674.internalDegree internalEdges v : ℕ) : ℝ))
      = (Real.pi / 3) * 6 - (Real.pi / 3) * (externalDegree v : ℝ)
        - (Real.pi / 3) * (OMA.S_arxiv_2406_08674.internalDegree internalEdges v : ℝ) := by
    intro v
    push_cast
    ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [hk]
  ring

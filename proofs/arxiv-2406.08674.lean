import OMAStatements.S_arxiv_2406_08674
import Mathlib

-- Problem: arxiv-2406.08674
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_08674.main := by
  intro V _ _ E ext
  have hc : ∀ s : Multiset V, ∑ v : V, s.count v = Multiset.card s := by
    intro s
    rw [← Multiset.toFinset_sum_count_eq s]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    exact Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))
  have hdeg : ∑ v : V, (OMA.S_arxiv_2406_08674.internalDegree E v : ℝ) = 2 * (Multiset.card E : ℝ) := by
    have h : ∑ v : V, OMA.S_arxiv_2406_08674.internalDegree E v = 2 * Multiset.card E := by
      unfold OMA.S_arxiv_2406_08674.internalDegree
      rw [hc]
      simp
      ring
    exact_mod_cast h
  simp only [Nat.cast_add]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hdeg]
  simp
  ring

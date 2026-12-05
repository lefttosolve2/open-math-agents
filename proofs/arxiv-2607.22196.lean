import OMAStatements.S_arxiv_2607_22196
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_22196.main := by
  intro X F
  have hX : Infinite X := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact (Infinite.of_injective F F.injective).false
  obtain ⟨g⟩ : Nonempty (ℕ ↪ X) := ⟨Infinite.natEmbedding X⟩
  refine ⟨fun n => {g n}, fun n => Finset.singleton_nonempty _, ?_⟩
  intro i j hij
  simp only [Function.onFun, Finset.disjoint_singleton]
  exact fun h => hij (g.injective h)

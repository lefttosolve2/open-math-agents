import OMAStatements.S_arxiv_2607_22196
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_22196.main := by
  intro X F
  haveI : Infinite (Finset X) := Infinite.of_injective F F.injective
  haveI : Infinite X := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    haveI := Fintype.ofFinite X
    exact not_finite (Finset X)
  let e := Infinite.natEmbedding X
  refine ⟨fun n => {e n}, fun n => Finset.singleton_nonempty _, ?_⟩
  intro i j hij
  simp only [Function.onFun, Finset.disjoint_singleton]
  exact fun h => hij (e.injective h)

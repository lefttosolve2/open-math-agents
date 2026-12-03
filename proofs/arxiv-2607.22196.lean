import OMAStatements.S_arxiv_2607_22196

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_22196.main := by
  intro X F
  classical
  have hinf : Infinite X := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    have : Fintype X := Fintype.ofFinite X
    have := Finite.of_injective F F.injective
    exact not_finite ℕ
  let e := Infinite.natEmbedding X
  refine ⟨fun n => {e n}, fun n => Finset.singleton_nonempty _, ?_⟩
  intro m n hmn
  simp only [Function.onFun, Finset.disjoint_singleton]
  exact fun h => hmn (e.injective h)

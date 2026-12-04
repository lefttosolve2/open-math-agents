import OMAStatements.S_arxiv_2404_11393
import Mathlib

/-!
If `T` is not contained in `Ω`, pick `y ∈ T` outside `Ω`. Two distinct points of `T` one of which
is outside `Ω` are adjacent by the pairwise hypothesis. Two distinct points `x, z` of `T` inside
`Ω` are both adjacent to `y`, so if they were not adjacent, two-convexity would put `y` in `Ω`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11393.main := by
  intro V G Ω hconv T hT hpair
  show T.Nonempty ∧ ((↑T : Set V) ⊆ Ω ∨ G.IsClique (↑T : Set V))
  refine ⟨hT, ?_⟩
  by_cases hsub : (↑T : Set V) ⊆ Ω
  · exact Or.inl hsub
  · right
    obtain ⟨y, hyT, hyΩ⟩ := Set.not_subset.mp hsub
    rw [SimpleGraph.isClique_iff]
    intro x hx z hz hxz
    by_cases hxΩ : x ∈ Ω
    · by_cases hzΩ : z ∈ Ω
      · by_contra hadj
        have hxy : x ≠ y := fun h => hyΩ (by rw [← h]; exact hxΩ)
        have hyz : y ≠ z := fun h => hyΩ (by rw [h]; exact hzΩ)
        have h1 : G.Adj x y := by
          rcases hpair hx hyT hxy with h | h
          · exact h
          · exact absurd h.2 hyΩ
        have h2 : G.Adj y z := by
          rcases hpair hyT hz hyz with h | h
          · exact h
          · exact absurd h.1 hyΩ
        exact hyΩ (hconv hxΩ hzΩ hxz h1 h2 hadj)
      · rcases hpair hx hz hxz with h | h
        · exact h
        · exact absurd h.2 hzΩ
    · rcases hpair hx hz hxz with h | h
      · exact h
      · exact absurd h.1 hxΩ

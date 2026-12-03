import OMAStatements.S_arxiv_2502_09072
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_09072.main := by
  intro n r s E hE u v hu hv hr
  have hsplit : E.filter (fun e => u e.1 < u e.2) =
      E.filter (fun e => v e.1 < v e.2) ∪ E.filter (fun e => v e.1 = v e.2 ∧ u e.1 < u e.2) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨he, h⟩
      rcases lt_trichotomy (v e.1) (v e.2) with h1 | h1 | h1
      · exact Or.inl ⟨he, h1⟩
      · exact Or.inr ⟨he, h1, h⟩
      · exact absurd h (lt_asymm (hr _ _ h1))
    · rintro (⟨he, h⟩ | ⟨he, _, h⟩)
      · exact ⟨he, hr _ _ h⟩
      · exact ⟨he, h⟩
  rw [hsplit, Finset.card_union_of_disjoint
    (Finset.disjoint_filter.2 fun e _ h1 h2 => absurd h2.1 (ne_of_lt h1))]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e => v e.1) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨he, h1, h2⟩, h3⟩
    exact ⟨he, h3, h1.symm.trans h3, h2⟩
  · rintro ⟨he, h1, h2, h3⟩
    exact ⟨⟨he, h1.trans h2.symm, h3⟩, h1⟩

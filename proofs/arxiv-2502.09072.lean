import OMAStatements.S_arxiv_2502_09072
import Mathlib

/-!
Split the edges with `u e.1 < u e.2` according to whether `v e.1 < v e.2`. Those with
`v e.1 < v e.2` are all the edges with `v e.1 < v e.2` (refinement hypothesis). For the others,
`v e.2 < v e.1` is impossible (it would give `u e.2 < u e.1`), so `v e.1 = v e.2`; group them by
the common value `c`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_09072.main := by
  intro n r s E _ u v _ _ hrefine
  have h1 : E.filter (fun e => v e.1 < v e.2)
      = (E.filter (fun e => u e.1 < u e.2)).filter (fun e => v e.1 < v e.2) := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hv⟩
      exact ⟨⟨he, hrefine _ _ hv⟩, hv⟩
    · rintro ⟨⟨he, _⟩, hv⟩
      exact ⟨he, hv⟩
  have h2 : ∀ c : Fin s, E.filter (fun e => v e.1 = c ∧ v e.2 = c ∧ u e.1 < u e.2)
      = ((E.filter (fun e => u e.1 < u e.2)).filter (fun e => ¬ v e.1 < v e.2)).filter
          (fun e => v e.1 = c) := by
    intro c
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, ha, hb, hc⟩
      refine ⟨⟨⟨he, hc⟩, ?_⟩, ha⟩
      rw [ha, hb]
      exact lt_irrefl c
    · rintro ⟨⟨⟨he, hc⟩, hnv⟩, ha⟩
      refine ⟨he, ha, ?_, hc⟩
      rcases lt_trichotomy (v e.1) (v e.2) with h | h | h
      · exact absurd h hnv
      · rw [← h]
        exact ha
      · exact absurd (hrefine _ _ h) (lt_asymm hc)
  have h3 := Finset.card_eq_sum_card_fiberwise (f := fun e : Fin n × Fin n => v e.1)
    (s := (E.filter (fun e => u e.1 < u e.2)).filter (fun e => ¬ v e.1 < v e.2))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have h4 := Finset.card_filter_add_card_filter_not
    (s := E.filter (fun e => u e.1 < u e.2)) (fun e => v e.1 < v e.2)
  rw [h1]
  simp only [h2]
  rw [← h3]
  exact h4.symm

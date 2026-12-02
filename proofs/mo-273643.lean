import OMAStatements.S_mo_273643
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273643.main := by
  intro M N d A hA rows
  refine ⟨Finset.univ.filter (fun j => ∀ i ∈ rows, A i j = false), ?_, ?_⟩
  · have hsub : (Finset.univ.filter (fun j => ∀ i ∈ rows, A i j = false))ᶜ ⊆
        rows.biUnion (fun i => Finset.univ.filter (fun j => A i j = true)) := by
      intro j hj
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
        Bool.not_eq_false] at hj
      obtain ⟨i, hi, hij⟩ := hj
      exact Finset.mem_biUnion.2 ⟨i, hi, by simp [hij]⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le_card_mul rows _ d (fun i _ => hA i)
    have h3 := Finset.card_compl (Finset.univ.filter (fun j => ∀ i ∈ rows, A i j = false))
    simp only [Fintype.card_fin] at h3
    omega
  · intro i hi j hj
    exact (Finset.mem_filter.1 hj).2 i hi

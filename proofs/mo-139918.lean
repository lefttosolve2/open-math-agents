import OMAStatements.S_mo_139918
import Mathlib
open OMA.S_mo_139918

theorem OMA.solution : type_of% @OMA.S_mo_139918.main := by
  classical
  intro X inst R S B hr hs hp hb h
  let U := S.biUnion (forbidden R)
  have hu : U.card < Fintype.card X := calc
    U.card ≤ ∑ x ∈ S, (forbidden R x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, B := Finset.sum_le_sum hb
    _ = S.card * B := by simp
    _ < _ := h
  have hex : ∃ z : X, z ∉ U := by
    by_contra! hall
    have hh : Finset.univ ⊆ U := fun z _ => hall z
    have hc := Finset.card_le_card hh
    simp at hc
    omega
  obtain ⟨z, hz⟩ := hex
  have free : ∀ x ∈ S, ¬ R x z := by
    intro x hx hh
    apply hz
    apply Finset.mem_biUnion.mpr
    refine ⟨x, hx, ?_⟩
    simpa [forbidden] using hh
  have hn : z ∉ S := fun hh => free z hh (hr z)
  refine ⟨insert z S, Finset.subset_insert _ _, ?_, by simp [hn]⟩
  intro x hx y hy hne
  simp only [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · exact (hne rfl).elim
    · exact fun hh => free y hy (hs _ _ hh)
  · rcases hy with rfl | hy
    · exact free x hx
    · exact hp x hx y hy hne
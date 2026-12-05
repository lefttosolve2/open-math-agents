import OMAStatements.S_mo_194133
import Mathlib

/-!
The partition hypotheses are not needed. If the trace of `P` on `S` is contained in the trace of
`Q` on `S`, the same holds on every `T ⊆ S` (each `T ∩ R` equals `T ∩ (S ∩ R)`), and the trace of
a meet on `T` is made of the sets `(T ∩ R) ∩ (T ∩ R')`, so it is controlled by the two traces.
Transitivity and compatibility use the intersection of the two filter sets.
-/

theorem OMA.solution : type_of% @OMA.S_mo_194133.main := by
  intro X Z
  have h1 : ∀ (S T : Set X) (P Q : Set (Set X)), T ⊆ S →
      OMA.S_mo_194133.trace S P ⊆ OMA.S_mo_194133.trace S Q →
      OMA.S_mo_194133.trace T P ⊆ OMA.S_mo_194133.trace T Q := by
    intro S T P Q hTS hsub A hA
    obtain ⟨⟨R, hR, rfl⟩, hne⟩ := hA
    have hne' : S ∩ R ∉ ({∅} : Set (Set X)) :=
      fun h => hne (Set.subset_eq_empty (Set.inter_subset_inter_left R hTS) h)
    obtain ⟨⟨R', hR', hEq⟩, -⟩ := hsub (Set.mem_sdiff_of_mem ⟨R, hR, rfl⟩ hne')
    refine Set.mem_sdiff_of_mem ⟨R', hR', ?_⟩ hne
    calc T ∩ R = T ∩ (S ∩ R) := by rw [← Set.inter_assoc, Set.inter_eq_left.2 hTS]
      _ = T ∩ (S ∩ R') := by rw [hEq]
      _ = T ∩ R' := by rw [← Set.inter_assoc, Set.inter_eq_left.2 hTS]
  have h2 : ∀ (T : Set X) (P Q P' Q' : Set (Set X)),
      OMA.S_mo_194133.trace T P ⊆ OMA.S_mo_194133.trace T Q →
      OMA.S_mo_194133.trace T P' ⊆ OMA.S_mo_194133.trace T Q' →
      OMA.S_mo_194133.trace T (OMA.S_mo_194133.meet P P') ⊆
        OMA.S_mo_194133.trace T (OMA.S_mo_194133.meet Q Q') := by
    intro T P Q P' Q' hs hs' A hA
    obtain ⟨⟨M, ⟨⟨R, hR, R', hR', rfl⟩, -⟩, rfl⟩, hne⟩ := hA
    have hne1 : T ∩ R ∉ ({∅} : Set (Set X)) := fun h => hne (Set.subset_eq_empty
      (Set.inter_subset_inter_right T Set.inter_subset_left) h)
    have hne2 : T ∩ R' ∉ ({∅} : Set (Set X)) := fun h => hne (Set.subset_eq_empty
      (Set.inter_subset_inter_right T Set.inter_subset_right) h)
    obtain ⟨⟨Q1, hQ1, e1⟩, -⟩ := hs (Set.mem_sdiff_of_mem ⟨R, hR, rfl⟩ hne1)
    obtain ⟨⟨Q2, hQ2, e2⟩, -⟩ := hs' (Set.mem_sdiff_of_mem ⟨R', hR', rfl⟩ hne2)
    have key : T ∩ (R ∩ R') = T ∩ (Q1 ∩ Q2) := by
      rw [Set.inter_inter_distrib_left, e1, e2, ← Set.inter_inter_distrib_left]
    have hsub : T ∩ (R ∩ R') ⊆ Q1 ∩ Q2 := by
      rw [key]
      exact Set.inter_subset_right
    have hQne : Q1 ∩ Q2 ∉ ({∅} : Set (Set X)) := fun h => hne (Set.subset_eq_empty hsub h)
    exact Set.mem_sdiff_of_mem
      ⟨Q1 ∩ Q2, Set.mem_sdiff_of_mem ⟨Q1, hQ1, Q2, hQ2, rfl⟩ hQne, key⟩ hne
  refine ⟨fun P _ => ⟨Set.univ, Filter.univ_mem, rfl⟩,
    fun P Q _ _ ⟨S, hS, h⟩ => ⟨S, hS, h.symm⟩, ?_, ?_⟩
  · rintro P Q R - - - ⟨S, hS, h⟩ ⟨S', hS', h'⟩
    refine ⟨S ∩ S', Filter.inter_mem hS hS', Set.Subset.antisymm ?_ ?_⟩
    · exact (h1 S _ P Q Set.inter_subset_left h.le).trans
        (h1 S' _ Q R Set.inter_subset_right h'.le)
    · exact (h1 S' _ R Q Set.inter_subset_right h'.ge).trans
        (h1 S _ Q P Set.inter_subset_left h.ge)
  · rintro P Q P' Q' - - - - ⟨S, hS, h⟩ ⟨S', hS', h'⟩
    refine ⟨S ∩ S', Filter.inter_mem hS hS', Set.Subset.antisymm ?_ ?_⟩
    · exact h2 _ P Q P' Q' (h1 S _ P Q Set.inter_subset_left h.le)
        (h1 S' _ P' Q' Set.inter_subset_right h'.le)
    · exact h2 _ Q P Q' P' (h1 S _ Q P Set.inter_subset_left h.ge)
        (h1 S' _ Q' P' Set.inter_subset_right h'.ge)

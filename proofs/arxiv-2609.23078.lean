import OMAStatements.S_arxiv_2609_23078
import Mathlib

namespace OMA.PExtremal

/-- An extremal set containing the lowest point contains everything reachable from it. -/
theorem eq_univ_of_lowest_mem {B I : Type*} (string : I → B → Set B) (head : I → B → B)
    (lowest : B)
    (reachable : ∀ x, Relation.ReflTransGen
      (fun u v => ∃ i b, u ∈ string i b ∧ u ≠ head i b ∧ v ∈ string i b) lowest x)
    (A : Set B) (hA : OMA.S_arxiv_2609_23078.Extremal string head A) (hl : lowest ∈ A) :
    A = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hr := reachable x
  induction hr with
  | refl => exact hl
  | @tail u w _ hstep ih =>
    obtain ⟨i, b, hu, hne, hv⟩ := hstep
    rcases hA i b with h | h | h
    · have hmem : u ∈ string i b ∩ A := ⟨hu, ih⟩
      rw [h] at hmem
      simp at hmem
    · have hmem : w ∈ string i b ∩ A := by
        rw [h]
        exact hv
      exact hmem.2
    · have hmem : u ∈ string i b ∩ A := ⟨hu, ih⟩
      rw [h, Set.mem_singleton_iff] at hmem
      exact absurd hmem hne

end OMA.PExtremal

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_23078.main := by
  intro B I _ string head head_mem lowest reachable
  set S := {A : Set B | OMA.S_arxiv_2609_23078.Extremal string head A ∧ A ≠ Set.univ} with hS
  have hlow : ∀ A ∈ S, lowest ∉ A := fun A hA hl =>
    hA.2 (OMA.PExtremal.eq_univ_of_lowest_mem string head lowest reachable A hA.1 hl)
  have hU : ⋃₀ S ∈ S := by
    refine ⟨?_, ?_⟩
    · intro i b
      by_cases h1 : ∃ A ∈ S, string i b ⊆ A
      · right
        left
        obtain ⟨A, hA, hsub⟩ := h1
        apply Set.Subset.antisymm Set.inter_subset_left
        intro x hx
        exact ⟨hx, A, hA, hsub hx⟩
      · by_cases h2 : ∃ A ∈ S, head i b ∈ A
        · right
          right
          ext x
          constructor
          · rintro ⟨hx, A, hA, hxA⟩
            rcases hA.1 i b with h | h | h
            · have hmem : x ∈ string i b ∩ A := ⟨hx, hxA⟩
              rw [h] at hmem
              simp at hmem
            · refine (h1 ⟨A, hA, ?_⟩).elim
              intro y hy
              have hmem : y ∈ string i b ∩ A := by
                rw [h]
                exact hy
              exact hmem.2
            · have hmem : x ∈ string i b ∩ A := ⟨hx, hxA⟩
              rw [h] at hmem
              exact hmem
          · intro hx
            rw [Set.mem_singleton_iff] at hx
            subst hx
            obtain ⟨A, hA, hhA⟩ := h2
            exact ⟨head_mem i b, A, hA, hhA⟩
        · left
          ext x
          constructor
          · rintro ⟨hx, A, hA, hxA⟩
            rcases hA.1 i b with h | h | h
            · have hmem : x ∈ string i b ∩ A := ⟨hx, hxA⟩
              rw [h] at hmem
              exact hmem
            · refine (h1 ⟨A, hA, ?_⟩).elim
              intro y hy
              have hmem : y ∈ string i b ∩ A := by
                rw [h]
                exact hy
              exact hmem.2
            · have hmem : x ∈ string i b ∩ A := ⟨hx, hxA⟩
              rw [h, Set.mem_singleton_iff] at hmem
              refine (h2 ⟨A, hA, ?_⟩).elim
              rw [← hmem]
              exact hxA
          · intro hx
            simp at hx
    · intro h
      have hl : lowest ∈ ⋃₀ S := by
        rw [h]
        exact Set.mem_univ _
      obtain ⟨A, hA, hlA⟩ := hl
      exact hlow A hA hlA
  refine ⟨⋃₀ S, ⟨hU, fun A hA => Set.subset_sUnion_of_mem hA⟩, ?_⟩
  intro A' hA'
  exact Set.Subset.antisymm (Set.subset_sUnion_of_mem hA'.1) (hA'.2 hU)

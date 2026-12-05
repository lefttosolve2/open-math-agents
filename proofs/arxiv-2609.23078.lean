import OMAStatements.S_arxiv_2609_23078
import Mathlib

open OMA.S_arxiv_2609_23078

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_23078.main := by
  intro B I _ string head head_mem lowest reachable
  classical
  set F := {A : Set B | Extremal string head A ∧ A ≠ Set.univ} with hF
  have hlow : ∀ A, Extremal string head A → lowest ∈ A → ∀ x, x ∈ A := by
    intro A hA hl x
    induction reachable x with
    | refl => exact hl
    | @tail u v _ hstep ih =>
      obtain ⟨i, b, hu, hne, hv⟩ := hstep
      rcases hA i b with h | h | h
      · have : u ∈ string i b ∩ A := ⟨hu, ih⟩
        rw [h] at this
        exact this.elim
      · have : v ∈ string i b ∩ A := by rw [h]; exact hv
        exact this.2
      · have : u ∈ string i b ∩ A := ⟨hu, ih⟩
        rw [h] at this
        exact absurd this hne
  set Astar := ⋃₀ F with hAstar
  have hext : Extremal string head Astar := by
    intro i b
    by_cases h1 : ∃ A ∈ F, string i b ∩ A = string i b
    · right; left
      obtain ⟨A, hAF, hA⟩ := h1
      apply Set.Subset.antisymm Set.inter_subset_left
      intro x hx
      have : x ∈ string i b ∩ A := by rw [hA]; exact hx
      exact ⟨hx, Set.mem_sUnion_of_mem this.2 hAF⟩
    · push_neg at h1
      by_cases h2 : ∃ A ∈ F, string i b ∩ A = {head i b}
      · right; right
        obtain ⟨A, hAF, hA⟩ := h2
        apply Set.Subset.antisymm
        · rintro x ⟨hxs, A', hA'F, hxA'⟩
          rcases hA'F.1 i b with h | h | h
          · have : x ∈ string i b ∩ A' := ⟨hxs, hxA'⟩
            rw [h] at this
            exact this.elim
          · exact absurd h (h1 A' hA'F)
          · have : x ∈ string i b ∩ A' := ⟨hxs, hxA'⟩
            rw [h] at this
            exact this
        · intro x hx
          rw [Set.mem_singleton_iff] at hx
          subst hx
          have : head i b ∈ string i b ∩ A := by rw [hA]; rfl
          exact ⟨this.1, Set.mem_sUnion_of_mem this.2 hAF⟩
      · push_neg at h2
        left
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hxs, A', hA'F, hxA'⟩
        rcases hA'F.1 i b with h | h | h
        · have : x ∈ string i b ∩ A' := ⟨hxs, hxA'⟩
          rw [h] at this
          exact this
        · exact h1 A' hA'F h
        · exact h2 A' hA'F h
  have hproper : Astar ≠ Set.univ := by
    intro h
    have : lowest ∈ Astar := by rw [h]; trivial
    obtain ⟨A, hAF, hlA⟩ := this
    exact hAF.2 (Set.eq_univ_of_forall (hlow A hAF.1 hlA))
  have hgreat : IsGreatest F Astar :=
    ⟨⟨hext, hproper⟩, fun A hA => Set.subset_sUnion_of_mem hA⟩
  exact ⟨Astar, hgreat, fun A hA => hA.unique hgreat⟩
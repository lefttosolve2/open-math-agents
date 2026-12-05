import OMAStatements.S_arxiv_2609_23078
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_23078.main := by
  intro B I _ string head head_mem lowest reachable
  have key : ∀ A : Set B, OMA.S_arxiv_2609_23078.Extremal string head A → lowest ∈ A →
      A = Set.univ := by
    intro A hA hl
    have step : ∀ x, Relation.ReflTransGen
        (fun u v => ∃ i b, u ∈ string i b ∧ u ≠ head i b ∧ v ∈ string i b) lowest x → x ∈ A := by
      intro x hx
      induction hx with
      | refl => exact hl
      | tail _ huv ih =>
        obtain ⟨i, b, hu, hne, hv⟩ := huv
        rcases hA i b with h | h | h
        · have h3 : _ ∈ string i b ∩ A := ⟨hu, ih⟩
          rw [h] at h3
          exact absurd h3 (Set.notMem_empty _)
        · exact Set.inter_eq_left.mp h hv
        · have h3 : _ ∈ string i b ∩ A := ⟨hu, ih⟩
          rw [h] at h3
          exact absurd (Set.mem_singleton_iff.mp h3) hne
    exact Set.eq_univ_of_forall (fun x => step x (reachable x))
  obtain ⟨U, hmem⟩ : ∃ U : Set B, ∀ x, x ∈ U ↔
      ∃ A, OMA.S_arxiv_2609_23078.Extremal string head A ∧ A ≠ Set.univ ∧ x ∈ A :=
    ⟨{x | ∃ A, OMA.S_arxiv_2609_23078.Extremal string head A ∧ A ≠ Set.univ ∧ x ∈ A},
      fun x => Iff.rfl⟩
  have hE : OMA.S_arxiv_2609_23078.Extremal string head U := by
    intro i b
    by_cases h1 : ∃ A, OMA.S_arxiv_2609_23078.Extremal string head A ∧ A ≠ Set.univ ∧
        string i b ∩ A = string i b
    · obtain ⟨A, hA, hAn, hAe⟩ := h1
      right; left
      apply Set.inter_eq_left.mpr
      intro x hx
      exact (hmem x).mpr ⟨A, hA, hAn, Set.inter_eq_left.mp hAe hx⟩
    · by_cases h2 : ∃ A, OMA.S_arxiv_2609_23078.Extremal string head A ∧ A ≠ Set.univ ∧
          string i b ∩ A = {head i b}
      · obtain ⟨A, hA, hAn, hAe⟩ := h2
        right; right
        ext x
        constructor
        · rintro ⟨hx, hxU⟩
          obtain ⟨A', hA', hAn', hxA'⟩ := (hmem x).mp hxU
          have h3 : x ∈ string i b ∩ A' := ⟨hx, hxA'⟩
          rcases hA' i b with h | h | h
          · rw [h] at h3; exact absurd h3 (Set.notMem_empty _)
          · exact absurd ⟨A', hA', hAn', h⟩ h1
          · rw [h] at h3; exact h3
        · intro hx
          have h3 : x ∈ string i b ∩ A := by rw [hAe]; exact hx
          exact ⟨h3.1, (hmem x).mpr ⟨A, hA, hAn, h3.2⟩⟩
      · left
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨hx, hxU⟩
        obtain ⟨A', hA', hAn', hxA'⟩ := (hmem x).mp hxU
        have h3 : x ∈ string i b ∩ A' := ⟨hx, hxA'⟩
        rcases hA' i b with h | h | h
        · rw [h] at h3; exact absurd h3 (Set.notMem_empty _)
        · exact h1 ⟨A', hA', hAn', h⟩
        · exact h2 ⟨A', hA', hAn', h⟩
  have hN : U ≠ Set.univ := by
    intro h
    have hl : lowest ∈ U := by rw [h]; exact Set.mem_univ _
    obtain ⟨A, hA, hAn, hlA⟩ := (hmem lowest).mp hl
    exact hAn (key A hA hlA)
  have hG : IsGreatest
      {A : Set B | OMA.S_arxiv_2609_23078.Extremal string head A ∧ A ≠ Set.univ} U :=
    ⟨⟨hE, hN⟩, fun A hA => fun x hx => (hmem x).mpr ⟨A, hA.1, hA.2, hx⟩⟩
  exact ⟨U, hG, fun A' hA' => hA'.unique hG⟩

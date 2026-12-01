import OMAReductions.R_wp_frankl_conjecture_R2

theorem OMA.solution : OMA.R_wp_frankl_conjecture_R2.H1 := by
  intro α F hU _hne ⟨x, hxF⟩
  refine ⟨x, ?_⟩
  letI : DecidablePred (fun A : Set α => x ∈ A) := fun _ => Classical.propDecidable _
  let F_in := F.filter (fun A => x ∈ A)
  let F_out := F.filter (fun A => x ∉ A)
  have hmaps : ∀ A ∈ F_out, A ∪ ({x} : Set α) ∈ F_in := by
    intro A hA
    rw [Finset.mem_filter] at hA ⊢
    exact ⟨hU A hA.1 {x} hxF, Set.mem_union_right A (Set.mem_singleton x)⟩
  have hinj : Set.InjOn (fun A : Set α => A ∪ {x}) (F_out : Set (Set α)) := by
    intro A hA B hB hEq
    dsimp only at hEq
    have hAx : x ∉ A := (Finset.mem_filter.mp hA).2
    have hBx : x ∉ B := (Finset.mem_filter.mp hB).2
    ext y
    constructor
    · intro hyA
      have hyU : y ∈ B ∪ {x} := hEq ▸ Set.mem_union_left {x} hyA
      rcases hyU with hyB | rfl
      · exact hyB
      · exact False.elim (hAx hyA)
    · intro hyB
      have hyU : y ∈ A ∪ {x} := hEq.symm ▸ Set.mem_union_left {x} hyB
      rcases hyU with hyA | rfl
      · exact hyA
      · exact False.elim (hBx hyB)
  have hle : F_out.card ≤ F_in.card := Finset.card_le_card_of_injOn (fun A => A ∪ {x}) hmaps hinj
  have hsum : F_in.card + F_out.card = F.card := by
    have hdisj : Disjoint F_in F_out := by
      rw [Finset.disjoint_left]; intro A h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : F_in ∪ F_out = F := by
      ext A; simp only [F_in, F_out, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  change F.card ≤ 2 * F_in.card
  omega

import OMAReductions.R_wp_frankl_conjecture_R1_H2_R1

-- Credit: @dogaozden

theorem OMA.R_wp_frankl_conjecture_R1_H2_R1.H1_holds :
    OMA.R_wp_frankl_conjecture_R1_H2_R1.H1 := by
  intro α F hU hne _ hI
  classical
  obtain ⟨A₀, hA₀F, hA₀⟩ := hne
  let below : Set α → ℕ := fun A => (F.filter (fun B => B ⊆ A)).card
  obtain ⟨A, hAm, hAmin⟩ := Finset.exists_min_image (F.filter (fun S => S.Nonempty)) below
    ⟨A₀, Finset.mem_filter.2 ⟨hA₀F, hA₀⟩⟩
  obtain ⟨hAF, hAne⟩ := Finset.mem_filter.1 hAm
  obtain ⟨x, hx⟩ := hAne
  refine ⟨x, ?_⟩
  have hdisj : ∀ S ∈ F, x ∉ S → Disjoint S A := by
    intro S hSF hxS
    by_contra hnd
    rw [Set.not_disjoint_iff_nonempty_inter] at hnd
    have hmem : S ∩ A ∈ F.filter (fun S => S.Nonempty) :=
      Finset.mem_filter.2 ⟨hI S hSF A hAF, hnd⟩
    have hle := hAmin _ hmem
    have hss : F.filter (fun B => B ⊆ S ∩ A) ⊂ F.filter (fun B => B ⊆ A) := by
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨A, ?_, ?_⟩
      · intro B hB
        obtain ⟨hBF, hBsub⟩ := Finset.mem_filter.1 hB
        exact Finset.mem_filter.2 ⟨hBF, hBsub.trans Set.inter_subset_right⟩
      · exact Finset.mem_filter.2 ⟨hAF, le_rfl⟩
      · intro hA
        have hsub := (Finset.mem_filter.1 hA).2
        exact hxS (hsub hx).1
    have := Finset.card_lt_card hss
    simp only [below] at hle
    omega
  have hinj : (F.filter (fun S => x ∉ S)).card ≤ (F.filter (fun S => x ∈ S)).card := by
    apply Finset.card_le_card_of_injOn (fun S => S ∪ A)
    · intro S hS
      obtain ⟨hSF, -⟩ := Finset.mem_filter.1 hS
      exact Finset.mem_filter.2 ⟨hU S hSF A hAF, Or.inr hx⟩
    · intro S hS T hT hST
      obtain ⟨hSF, hxS⟩ := Finset.mem_filter.1 hS
      obtain ⟨hTF, hxT⟩ := Finset.mem_filter.1 hT
      have hST' : S ∪ A = T ∪ A := hST
      have e1 : (S ∪ A) \ A = S := by
        rw [Set.union_diff_right]; exact (hdisj S hSF hxS).sdiff_eq_left
      have e2 : (T ∪ A) \ A = T := by
        rw [Set.union_diff_right]; exact (hdisj T hTF hxT).sdiff_eq_left
      rw [← e1, ← e2, hST']
  have hsplit : F.card ≤ (F.filter (fun S => x ∈ S)).card + (F.filter (fun S => x ∉ S)).card := by
    calc F.card ≤ (F.filter (fun S => x ∈ S) ∪ F.filter (fun S => x ∉ S)).card := by
          apply Finset.card_le_card
          intro S hS
          by_cases h : x ∈ S <;> simp [hS, h]
      _ ≤ _ := Finset.card_union_le _ _
  omega

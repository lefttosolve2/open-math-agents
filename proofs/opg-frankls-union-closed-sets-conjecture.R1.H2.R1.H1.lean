import OMAReductions.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1

-- Credit: @dogaozden

theorem OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1.H1_holds :
    OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1.H1 := by
  intro α _ F hne hU _ hI
  classical
  obtain ⟨A₀, hA₀F, hA₀⟩ := hne
  obtain ⟨A, hAm, hAmin⟩ := Finset.exists_min_image (F.filter (fun S => S.Nonempty)) Finset.card
    ⟨A₀, Finset.mem_filter.2 ⟨hA₀F, hA₀⟩⟩
  obtain ⟨hAF, hAne⟩ := Finset.mem_filter.1 hAm
  obtain ⟨x, hx⟩ := hAne
  refine ⟨x, ?_⟩
  have hdisj : ∀ S ∈ F, x ∉ S → Disjoint S A := by
    intro S hSF hxS
    by_contra hnd
    rw [Finset.not_disjoint_iff_nonempty_inter] at hnd
    have hmem : S ∩ A ∈ F.filter (fun S => S.Nonempty) :=
      Finset.mem_filter.2 ⟨hI S hSF A hAF, hnd⟩
    have hle := hAmin _ hmem
    have heq : S ∩ A = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hle
    have : x ∈ S ∩ A := by rw [heq]; exact hx
    exact hxS (Finset.mem_inter.1 this).1
  have hinj : (F.filter (fun S => x ∉ S)).card ≤ (F.filter (fun S => x ∈ S)).card := by
    apply Finset.card_le_card_of_injOn (fun S => S ∪ A)
    · intro S hS
      obtain ⟨hSF, -⟩ := Finset.mem_filter.1 hS
      exact Finset.mem_filter.2 ⟨hU S hSF A hAF, Finset.mem_union_right _ hx⟩
    · intro S hS T hT hST
      obtain ⟨hSF, hxS⟩ := Finset.mem_filter.1 hS
      obtain ⟨hTF, hxT⟩ := Finset.mem_filter.1 hT
      have e1 := Finset.union_sdiff_cancel_right (hdisj S hSF hxS)
      have e2 := Finset.union_sdiff_cancel_right (hdisj T hTF hxT)
      have hST' : S ∪ A = T ∪ A := hST
      rw [← e1, ← e2, hST']
  have hsplit : F.card ≤ (F.filter (fun S => x ∈ S)).card + (F.filter (fun S => x ∉ S)).card := by
    calc F.card ≤ (F.filter (fun S => x ∈ S) ∪ F.filter (fun S => x ∉ S)).card := by
          apply Finset.card_le_card
          intro S hS
          by_cases h : x ∈ S <;> simp [hS, h]
      _ ≤ _ := Finset.card_union_le _ _
  omega

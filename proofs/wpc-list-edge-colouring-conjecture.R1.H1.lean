import OMAReductions.R_wpc_list_edge_colouring_conjecture_R1

-- Credit: @dogaozden

open OMA.S_wpc_list_edge_colouring_conjecture in
theorem OMA.R_wpc_list_edge_colouring_conjecture_R1.H1_holds :
    OMA.R_wpc_list_edge_colouring_conjecture_R1.H1 := by
  intro V E _ ends _ hadj L hL
  classical
  have hne : {k : ℕ | ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e < k}.Nonempty := by
    refine ⟨Fintype.card E, fun e => (Fintype.equivFin E e : ℕ), ?_, fun e => (Fintype.equivFin E e).isLt⟩
    unfold IsProper
    intro e f hef h
    exact hef.1 ((Fintype.equivFin E).injective (Fin.ext h))
  have hge : Fintype.card E ≤ chromaticIndex ends := by
    unfold chromaticIndex
    apply le_csInf hne
    rintro k ⟨c, hc, hk⟩
    have inj : Function.Injective c := by
      intro e f h
      by_contra hef
      exact hc e f (hadj e f hef) h
    have := Finset.card_le_card_of_injOn c (s := Finset.univ) (t := Finset.range k)
      (fun e _ => by simpa using hk e) inj.injOn
    simpa using this
  obtain ⟨f, hf, hfL⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective L).1 (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simp
    · calc s.card ≤ Fintype.card E := Finset.card_le_univ s
        _ ≤ (L e).card := by rw [hL e]; exact hge
        _ ≤ (s.biUnion L).card := Finset.card_le_card (Finset.subset_biUnion_of_mem L he))
  refine ⟨f, ?_, hfL⟩
  unfold IsProper
  intro e g h
  exact hf.ne h.1

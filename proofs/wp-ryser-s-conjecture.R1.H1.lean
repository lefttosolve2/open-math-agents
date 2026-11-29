import OMAReductions.R_wp_ryser_s_conjecture_R1

-- Credit: @dogaozden

theorem OMA.R_wp_ryser_s_conjecture_R1.H1_holds : OMA.R_wp_ryser_s_conjecture_R1.H1 := by
  intro r hr V _ _ part H hH hdisj
  classical
  let i0 : Fin r := ⟨0, by omega⟩
  let pick : H → V := fun e => (hH e.1 e.2 i0).exists.choose
  have hpick : ∀ e : H, pick e ∈ (e : Finset V) := fun e => (hH e.1 e.2 i0).exists.choose_spec.1
  refine ⟨H.attach.image pick, ?_, H, subset_rfl, hdisj, ?_⟩
  · intro e he
    exact ⟨pick ⟨e, he⟩, Finset.mem_inter.2 ⟨hpick ⟨e, he⟩,
      Finset.mem_image.2 ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩⟩⟩
  · calc (H.attach.image pick).card ≤ H.attach.card := Finset.card_image_le
      _ = H.card := Finset.card_attach
      _ = 1 * H.card := (one_mul _).symm
      _ ≤ (r - 1) * H.card := Nat.mul_le_mul_right _ (by omega)

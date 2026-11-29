import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H1_R2.H1 := by
  classical
  intro S f
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro inj loop
    by_cases h : S.Nonempty
    · obtain ⟨q, hq⟩ := h
      have pred : ∃ p : ℕ, ∀ x ∈ S, f x = q → x = p := by
        by_cases hp : ∃ x ∈ S, f x = q
        · obtain ⟨p, hp, he⟩ := hp
          exact ⟨p, fun x hx e => inj hx hp (e.trans he.symm)⟩
        · exact ⟨q, fun x hx e => (hp ⟨x, hx, e⟩).elim⟩
      obtain ⟨p, hp⟩ := pred
      let U := ((S.erase q).erase (f q)).erase p
      have sub : U ⊆ S := fun _ hx =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      have avoid (x) (hx : x ∈ U) : x ≠ p ∧ x ≠ f q ∧ x ≠ q := by
        simp only [U, Finset.mem_erase] at hx
        exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
      have strict : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨sub, by
        intro he
        exact (avoid q (he.symm ▸ hq)).2.2 rfl⟩
      obtain ⟨T, ht, hd, hc⟩ := ih U strict (inj.mono sub) (fun x hx => loop x (sub hx))
      have fresh : q ∉ T := fun hx => (avoid q (ht hx)).2.2 rfl
      refine ⟨insert q T, Finset.insert_subset hq (ht.trans sub), ?_, ?_⟩
      · apply Finset.disjoint_left.mpr
        intro x hx hy
        obtain ⟨y, hym, rfl⟩ := Finset.mem_image.mp hy
        rcases Finset.mem_insert.mp hym with rfl | hy
        · rcases Finset.mem_insert.mp hx with e | hx
          · exact loop _ hq e
          · exact (avoid _ (ht hx)).2.1 rfl
        · rcases Finset.mem_insert.mp hx with e | hx
          · exact (avoid _ (ht hy)).1 (hp _ (sub (ht hy)) e)
          · exact Finset.disjoint_left.mp hd hx (Finset.mem_image_of_mem f hy)
      · rw [Finset.card_insert_of_notMem fresh]
        dsimp [U] at hc
        have loss (A : Finset ℕ) (x : ℕ) : A.card ≤ (A.erase x).card + 1 := by
          by_cases hx : x ∈ A
          · have := Finset.card_erase_of_mem hx
            have := Finset.card_pos.mpr ⟨x, hx⟩
            omega
          · simp [Finset.erase_eq_of_notMem hx]
        have := loss S q
        have := loss (S.erase q) (f q)
        have := loss ((S.erase q).erase (f q)) p
        omega
    · refine ⟨∅, by simp, by simp, ?_⟩
      simp [Finset.not_nonempty_iff_eq_empty.mp h]

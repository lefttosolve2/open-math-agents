import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H2_R2_H1_R1

private lemma interval_transversal (n : ℕ) :
    ∀ F : Finset (ℕ × ℕ), F.card ≤ n → (∀ e ∈ F, e.1 ≤ e.2) →
      ∃ D ⊆ F, ∃ T : Finset ℕ,
        (∀ e ∈ D, ∀ f ∈ D, e ≠ f → e.2 < f.1 ∨ f.2 < e.1) ∧
        T.card ≤ D.card ∧ ∀ e ∈ F, ∃ t ∈ T, e.1 ≤ t ∧ t ≤ e.2 := by
  classical
  induction n with
  | zero =>
    intro F hcard _
    have hF : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hF
    exact ⟨∅, Finset.Subset.refl _, ∅, by simp, by simp, by simp⟩
  | succ n ih =>
    intro F hcard hvalid
    by_cases hne : F.Nonempty
    · obtain ⟨e₀, he₀F, he₀min⟩ := Finset.exists_min_image F (fun e => e.2) hne
      let F' := F.filter (fun e => e₀.2 < e.1)
      have he₀_not : e₀ ∉ F' := by
        simp only [F', Finset.mem_filter, not_and]
        intro _
        exact Nat.not_lt.mpr (hvalid e₀ he₀F)
      have hsub : F' ⊆ F.erase e₀ := by
        intro e he
        rw [Finset.mem_erase]
        refine ⟨fun h => he₀_not (h ▸ he), (Finset.mem_filter.mp he).1⟩
      have hcard' : F'.card ≤ n := by
        have h1 : F'.card ≤ (F.erase e₀).card := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem he₀F] at h1
        omega
      obtain ⟨D', hD'F', T', hdisj', hT'D', hhit'⟩ :=
        ih F' hcard' (fun e he => hvalid e (Finset.mem_filter.mp he).1)
      have hD'F : D' ⊆ F := hD'F'.trans (Finset.filter_subset _ _)
      have he₀_not_D' : e₀ ∉ D' := fun h => he₀_not (hD'F' h)
      refine ⟨insert e₀ D', Finset.insert_subset he₀F hD'F, insert e₀.2 T', ?_, ?_, ?_⟩
      · intro e he f hf hef
        rcases Finset.mem_insert.mp he with rfl | heD' <;>
          rcases Finset.mem_insert.mp hf with rfl | hfD'
        · exact (hef rfl).elim
        · exact Or.inl (Finset.mem_filter.mp (hD'F' hfD')).2
        · exact Or.inr (Finset.mem_filter.mp (hD'F' heD')).2
        · exact hdisj' e heD' f hfD' hef
      · rw [Finset.card_insert_of_notMem he₀_not_D']
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hT'D')
      · intro e he
        by_cases hlt : e₀.2 < e.1
        · obtain ⟨t, htT', ht1, ht2⟩ := hhit' e (Finset.mem_filter.mpr ⟨he, hlt⟩)
          exact ⟨t, Finset.mem_insert_of_mem htT', ht1, ht2⟩
        · exact ⟨e₀.2, Finset.mem_insert_self _ _, Nat.not_lt.mp hlt, he₀min e he⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.refl _, ∅, by simp, by simp, by simp⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H2_R2_H1_R1.H1 :=
  fun F hvalid => interval_transversal F.card F le_rfl hvalid

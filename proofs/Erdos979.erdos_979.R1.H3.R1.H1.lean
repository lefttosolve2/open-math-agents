import OMAReductions.R_Erdos979_erdos_979_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R1_H3_R1.H1 := by
  intro h k hk
  have h_le : ∀ M : ℕ,
      (M : ℕ∞) ≤ Filter.limsup (fun n => (Erdos979.solutionSet n k).encard) Filter.atTop := by
    intro M
    refine Filter.le_limsup_of_frequently_le ?_ ⟨⊤, Filter.Eventually.of_forall fun _ => le_top⟩
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hN, T, hM, hT⟩ := h k hk M N
    refine ⟨n, hN, ?_⟩
    have hsub : (T : Set (Multiset ℕ)) ⊆ Erdos979.solutionSet n k := fun P hP => hT P hP
    calc
      (M : ℕ∞) ≤ (T.card : ℕ∞) := Nat.cast_le.mpr hM
      _ = (T : Set (Multiset ℕ)).encard := (Set.encard_coe_eq_coe_finsetCard T).symm
      _ ≤ (Erdos979.solutionSet n k).encard := Set.encard_le_encard hsub
  by_contra hne
  generalize hL : Filter.limsup (fun n => (Erdos979.solutionSet n k).encard) Filter.atTop = L at h_le hne
  lift L to ℕ using hne
  have h1 := Nat.cast_le.mp (h_le (L + 1))
  omega

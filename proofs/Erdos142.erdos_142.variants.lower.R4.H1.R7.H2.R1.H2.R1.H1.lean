import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1

/-! The extremal set size r k N is the sSup of a nonempty bounded set of naturals, hence attained. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1.H1 := by
  intro k N
  have hempty : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    intro t ht htap
    have ht0 : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    subst ht0
    obtain ⟨a, d, hcard, _⟩ := htap
    have hle : ENat.card (∅ : Set ℕ) ≤ 1 :=
      (ENat.card_le_one_iff_subsingleton (∅ : Set ℕ)).mpr ⟨fun ⟨_, hx⟩ => False.elim hx⟩
    rwa [hcard] at hle
  have hne : {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}.Nonempty :=
    ⟨0, ∅, Finset.empty_subset _, hempty, Finset.card_empty⟩
  have hbdd : BddAbove {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
    refine ⟨N, ?_⟩
    rintro c ⟨S, hS, -, rfl⟩
    exact (Finset.card_le_card hS).trans (by simp)
  obtain ⟨S, hSsub, hSap, hScard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨S, hSsub, hSap, hScard⟩

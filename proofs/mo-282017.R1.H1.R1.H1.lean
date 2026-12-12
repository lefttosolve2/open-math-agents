import OMAReductions.R_mo_282017_R1_H1_R1

namespace SmallRamsey282017

open OMA.S_mo_282017 SimpleGraph

private theorem lower_of_all {r s k : ℕ} (hk : Arrows r s k)
    (lower : ∀ n, Arrows r s n → k ≤ n) : R r s = k := by
  have hm : k ∈ {n : ℕ | Arrows r s n} := hk
  have h : sInf {n : ℕ | Arrows r s n} = k :=
    le_antisymm (csInf_le' hm) (le_csInf ⟨k, hm⟩ fun n hn => lower n hn)
  exact congrArg (fun n : ℕ => (n : ℤ)) h

theorem first_row (s : ℕ) (hs : 1 ≤ s) : R 1 s = 1 := by
  apply lower_of_all
  · intro G
    exact Or.inl ⟨{(0 : Fin 1)}, by simp⟩
  · intro n hn
    rcases hn (⊥ : SimpleGraph (Fin n)) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hcard := Finset.card_le_univ t
      rw [ht.card_eq, Fintype.card_fin] at hcard
      exact hcard
    · have hcard := Finset.card_le_univ t
      rw [ht.card_eq, Fintype.card_fin] at hcard
      exact hs.trans hcard

theorem second_row (s : ℕ) : R 2 s = s := by
  apply lower_of_all
  · intro G
    classical
    by_cases edge : ∃ a b, G.Adj a b
    · obtain ⟨a, b, hab⟩ := edge
      refine Or.inl ⟨{a, b}, ⟨?_, ?_⟩⟩
      · simpa using (isClique_pair (G := G)).2 (fun _ => hab)
      · simp [hab.ne]
    · refine Or.inr ⟨Finset.univ, ⟨?_, by simp⟩⟩
      intro a _ b _ hab
      exact (compl_adj G a b).2 ⟨hab, fun h => edge ⟨a, b, h⟩⟩
  · intro n hn
    rcases hn (⊥ : SimpleGraph (Fin n)) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact (by omega : ¬ 2 ≤ (1 : ℕ)) (isNClique_bot_iff.mp ht).1 |>.elim
    · have hcard := Finset.card_le_univ t
      rw [ht.card_eq, Fintype.card_fin] at hcard
      exact hcard

end SmallRamsey282017

theorem OMA.solution : OMA.R_mo_282017_R1_H1_R1.H1 := by
  intro n hn
  exact ⟨SmallRamsey282017.first_row n hn, SmallRamsey282017.second_row n⟩

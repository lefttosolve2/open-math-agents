import OMAStatements.S_mo_277276

open Finset OMA.S_mo_277276

theorem OMA.solution : type_of% @OMA.S_mo_277276.main := by
  intro L R _ _ _ _ E _ dL dR hl hr S
  constructor
  · calc
      S.card * dL = ∑ u ∈ S, ∑ v : R, if E u v then (1 : ℕ) else 0 := by
        simp [Finset.sum_boole, hl]
      _ = ∑ v : R, ∑ u ∈ S, if E u v then (1 : ℕ) else 0 := Finset.sum_comm
      _ ≤ ∑ v : R, if v ∈ neighbors E S then dR else 0 := by
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : v ∈ neighbors E S
        · rw [if_pos hv, Finset.sum_boole, ← hr v]
          exact Finset.card_le_card (Finset.filter_subset_filter _ (subset_univ S))
        · rw [if_neg hv]
          apply le_of_eq
          apply Finset.sum_eq_zero
          intro u hu
          exact if_neg (fun h => hv (mem_filter.mpr ⟨mem_univ _, u, hu, h⟩))
      _ = (neighbors E S).card * dR := by
        rw [← Finset.sum_filter]
        simp [neighbors]
  · intro u v
    have hmono {T U : Finset L} (h : T ⊆ U) : neighbors E T ⊆ neighbors E U := by
      intro r hr
      obtain ⟨_, x, hx, he⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨mem_univ _, x, h hx, he⟩
    have hbefore := Finset.card_sdiff_add_card_eq_card
      (hmono (Finset.erase_subset v S))
    have hafter := Finset.card_sdiff_add_card_eq_card
      (hmono (Finset.erase_subset_erase v (Finset.subset_insert u S)))
    dsimp
    omega

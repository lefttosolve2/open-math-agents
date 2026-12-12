import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H1_R1

-- Credit: @NathanNT
open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3_H1_R1.H2 := by
  intro C
  let D := ∏ p ∈ C.toFinset, (1+p) ^ C.count p
  refine ⟨D, ?_⟩
  intro X pos cnt
  -- Treat both weights together. Each label contributes one
  -- factor to the distinct product and at most C.count p extras.
  have split (f : ℕ → ℕ) (lo : ∀ p ∈ X, 0 < f p) (hi : ∀ p, f p ≤ 1+p) :
      ∃ u : ℕ, 0 < u ∧ u ≤ D ∧ (X.map f).prod = u * ∏ p ∈ X.toFinset, f p := by
    refine ⟨∏ p ∈ X.toFinset, f p ^ (X.count p - 1), ?_, ?_, ?_⟩
    · exact prod_pos fun p hp => pow_pos (lo p (List.mem_toFinset.mp hp)) _
    · calc
        _ ≤ ∏ p ∈ X.toFinset, (1+p) ^ C.count p := by
          refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p _ => ?_
          exact (Nat.pow_le_pow_left (hi p) _).trans
            (Nat.pow_le_pow_right (by omega) (Nat.sub_le_iff_le_add.mpr (cnt p)))
        _ ≤ ∏ p ∈ X.toFinset ∪ C.toFinset, (1+p) ^ C.count p := by
          apply prod_le_prod_of_subset_of_one_le subset_union_left (fun _ _ => Nat.zero_le _)
          intro p _ _
          exact Nat.one_le_pow _ _ (by omega)
        _ = D := by
          symm
          apply prod_subset subset_union_right
          intro p _ np
          have hp : p ∉ C := fun h => np (List.mem_toFinset.mpr h)
          rw [List.count_eq_zero_of_not_mem hp, pow_zero]
    · rw [prod_list_map_count, ← prod_mul_distrib]
      apply prod_congr rfl
      intro p hp
      have cp : 0 < X.count p := List.count_pos_iff.mpr (List.mem_toFinset.mp hp)
      rw [← pow_succ, Nat.sub_add_cancel cp]
  obtain ⟨u, up, ub, ux⟩ := split id pos (by intro p; change p ≤ 1+p; omega)
  obtain ⟨v, vp, vb, vx⟩ := split (fun p => 1+p) (by intros; omega) (fun _ => le_rfl)
  exact ⟨u, v, up, ub, vp, vb, by simpa using ux, vx⟩

import OMAReductions.R_Erdos396_erdos_396_R3_H2_R5

-- Step Erdos396.erdos_396.R3.H2.R5.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R5
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R3_H2_R5_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos396_erdos_396_R3_H2_R5.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R5.H1
  intro p n hp
  calc _ ≤ (((Finset.range (2 * n)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).image
          (fun r => r + 1)).card := (Finset.card_image_of_injective _ (add_left_injective 1)).ge
    _ ≤ _ := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
      rw [Finset.mem_range] at hr1
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hs : n % p ^ (r + 1) = n % p ^ r + p ^ r * (n / p ^ r % p) := by
        first
        | exact Nat.mod_pow_succ n r
        | exact Nat.mod_pow_succ
        | (rw [pow_succ]; exact Nat.mod_mul)
        | (rw [pow_succ, Nat.mod_mul])
      have hge : p ^ r * (n / p ^ r % p) ≤ n % p ^ (r + 1) := by
        rw [hs]
        exact Nat.le_add_left _ _
      calc p ^ (r + 1) = p ^ r * p := pow_succ p r
        _ ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ hr2
        _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
        _ ≤ 2 * (n % p ^ (r + 1)) := Nat.mul_le_mul_left 2 hge

end ODStep_Erdos396_erdos_396_R3_H2_R5_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R5.H1 := ODStep_Erdos396_erdos_396_R3_H2_R5_H1.leaf

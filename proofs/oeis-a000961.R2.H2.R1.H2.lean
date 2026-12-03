import OMAReductions.R_oeis_a000961_R2_H2_R1

open Finset

/-- Decreasing every factor by one loses at most the sum of the complementary products. -/
private theorem product_le_with_complements (T : Finset ℕ) :
    (∀ a ∈ T, 1 ≤ a) →
    (∏ a ∈ T, (a : ℤ)) ≤
      (∏ a ∈ T, ((a : ℤ) - 1)) + ∑ a ∈ T, ∏ r ∈ T.erase a, (r : ℤ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
      intro positive
      let P := ∏ r ∈ T, (r : ℤ)
      let Q := ∏ r ∈ T, ((r : ℤ) - 1)
      let R := ∑ b ∈ T, ∏ r ∈ T.erase b, (r : ℤ)
      have hIa : (1 : ℤ) ≤ (a : ℤ) :=
        Int.ofNat_le.mpr (positive a (mem_insert_self a T))
      have hR : 0 ≤ R := Finset.sum_nonneg fun b _ =>
        Finset.prod_nonneg fun r _ => Int.natCast_nonneg r
      have hIH : P ≤ Q + R := ih (fun r hr => positive r (mem_insert_of_mem hr))
      have hsum :
          (∑ b ∈ T, ∏ r ∈ (insert a T).erase b, (r : ℤ)) = (a : ℤ) * R := by
        dsimp only [R]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro b hb
        have hab : a ≠ b := fun heq => ha (heq.symm ▸ hb)
        have hnot : a ∉ T.erase b := fun h => ha (mem_of_mem_erase h)
        rw [Finset.erase_insert_of_ne hab, Finset.prod_insert hnot]
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Finset.sum_insert ha, Finset.erase_insert ha, hsum]
      change (a : ℤ) * P ≤ ((a : ℤ) - 1) * Q + (P + (a : ℤ) * R)
      calc
        (a : ℤ) * P = ((a : ℤ) - 1) * P + P := by
          rw [sub_mul, one_mul, sub_add_cancel]
        _ ≤ ((a : ℤ) - 1) * (Q + R) + P :=
          add_le_add (mul_le_mul_of_nonneg_left hIH (sub_nonneg.mpr hIa)) le_rfl
        _ = ((a : ℤ) - 1) * Q + (P + ((a : ℤ) - 1) * R) := by
          rw [mul_add]
          ac_rfl
        _ ≤ _ := by
          have hr : ((a : ℤ) - 1) * R ≤ (a : ℤ) * R :=
            mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hR
          exact add_le_add le_rfl (add_le_add le_rfl hr)

theorem OMA.solution : OMA.R_oeis_a000961_R2_H2_R1.H2 := by
  intro T _ primes
  exact product_le_with_complements T (fun r hr => (primes r hr).1.pos)


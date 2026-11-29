import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n p hp _
  have key : ∀ j, 1 ≤ j → p ≤ 2 * ((n / p ^ (j - 1)) % p) → p ^ j ≤ 2 * (n % p ^ j) := by
    intro j hj h
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h
    rw [pow_succ, Nat.mod_mul]
    calc p ^ j' * p ≤ p ^ j' * (2 * (n / p ^ j' % p)) := Nat.mul_le_mul_left _ h
      _ = 2 * (p ^ j' * (n / p ^ j' % p)) := by ring
      _ ≤ 2 * (n % p ^ j' + p ^ j' * (n / p ^ j' % p)) :=
          Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  refine ⟨hj.1, key j ?_ hj.2⟩
  have h1 := hj.1
  rw [Finset.mem_Icc] at h1
  omega

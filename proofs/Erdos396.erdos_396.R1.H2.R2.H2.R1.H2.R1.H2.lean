import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro n p hp _
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  obtain ⟨hj1, hP⟩ := hj
  rw [Finset.mem_Ico] at hj1
  refine ⟨Finset.mem_Icc.mpr ⟨hj1.1, ?_⟩, hP⟩
  apply Nat.le_log_of_pow_le hp.one_lt
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hP
  have h1 : p ^ j' * (n / p ^ j') ≤ n := Nat.mul_div_le n (p ^ j')
  have h2 : (n / p ^ j') % p ≤ n / p ^ j' := Nat.mod_le _ _
  have h4 : p ^ j' * ((n / p ^ j') % p) ≤ p ^ j' * (n / p ^ j') := Nat.mul_le_mul_left _ h2
  rw [pow_succ]
  calc p ^ j' * p ≤ p ^ j' * (2 * ((n / p ^ j') % p)) := Nat.mul_le_mul_left _ hP
    _ = 2 * (p ^ j' * ((n / p ^ j') % p)) := by ring
    _ ≤ 2 * n := by omega

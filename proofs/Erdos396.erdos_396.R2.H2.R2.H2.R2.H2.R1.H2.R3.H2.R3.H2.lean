import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3.H2 := by
  intro p m j hp hj hcarry
  haveI : Fact p.Prime := ⟨hp⟩
  let b := max (Nat.log p (m + m) + 1) (j + 1)
  have hnb : Nat.log p (m + m) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hval := padicValNat_choose' (p := p) (n := m) (k := m) hnb
  have hjmem : j ∈ (Finset.Ico 1 b).filter (fun i => p ^ i ≤ m % p ^ i + m % p ^ i) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hj, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)⟩, by omega⟩
  have hpos : 0 < padicValNat p ((m + m).choose m) := by
    rw [hval]
    exact Finset.card_pos.mpr ⟨j, hjmem⟩
  have hdvd : p ^ 1 ∣ (m + m).choose m :=
    (pow_dvd_pow p hpos).trans pow_padicValNat_dvd
  rw [pow_one, ← two_mul, ← Nat.centralBinom_eq_two_mul_choose] at hdvd
  exact hdvd

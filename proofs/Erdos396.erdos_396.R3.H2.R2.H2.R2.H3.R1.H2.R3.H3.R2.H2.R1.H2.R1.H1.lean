import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R1_H2_R1

/-! Factorial divisibility supplies a bound on the prime valuation and on the number of carries. -/

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R3.H3.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R1.H2.R3.H3.R2.H2.R1.H2.R1
-- Credit: @asieke
-- H1 := ∀ p k n : ℕ, p.Prime → p ≤ 2 * (k + 1) → k < n → (2 * (k + 1)).factorial ^ (k + 1) ∣ n + 1 →     ∀ i ≤ k, (n - i).factorization p ≤       ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R1_H2_R1.H1 := by
  intro p k n hp hpBound hkn hFactorial i hi
  have hPower : p ^ (k + 1) ∣ n + 1 :=
    (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpBound) (k + 1)).trans hFactorial
  have hkPower : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp.one_lt
  have hnPower : p ^ (k + 1) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hPower
  have hni : n - i ≠ 0 := by omega
  have hValuation : (n - i).factorization p ≤ k := by
    by_contra! h
    have hDiv : p ^ (k + 1) ∣ n - i :=
      (hp.pow_dvd_iff_le_factorization hni).2 (by omega)
    have hiDiv : p ^ (k + 1) ∣ i + 1 := by
      have hSub : n + 1 - (n - i) = i + 1 := by omega
      rw [← hSub]
      exact Nat.dvd_sub hPower hDiv
    have hle := Nat.le_of_dvd (Nat.succ_pos i) hiDiv
    omega
  calc
    (n - i).factorization p ≤ k + 1 := by omega
    _ = (Finset.Icc 1 (k + 1)).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hjPos, hjUpper⟩ := Finset.mem_Icc.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hjPos, by omega⟩, ?_⟩
      have hjDiv : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hjUpper).trans hPower
      have hRemainderDiv : p ^ j ∣ n % (p ^ j) + 1 := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]
        exact Nat.mod_eq_zero_of_dvd hjDiv
      have hRemainderLower : p ^ j ≤ n % (p ^ j) + 1 :=
        Nat.le_of_dvd (Nat.succ_pos _) hRemainderDiv
      have hRemainderUpper : n % (p ^ j) < p ^ j :=
        Nat.mod_lt _ (Nat.pow_pos hp.pos)
      have hRemainder : n % (p ^ j) = p ^ j - 1 := by
        have heq := le_antisymm (Nat.succ_le_of_lt hRemainderUpper) hRemainderLower
        exact (Nat.sub_eq_of_eq_add heq.symm).symm
      have hjPower : 1 < p ^ j := Nat.one_lt_pow (by omega) hp.one_lt
      rw [hRemainder]
      omega


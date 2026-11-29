import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R1
-- Credit: @pawvazelk-arch

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1.H1 := by
  intro n hn hnsq
  by_contra hno
  apply hnsq
  rw [Nat.squarefree_iff_prime_squarefree]
  intro r hrp hr2s
  apply hno
  have hpos : 0 < n := hn.2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd2 : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h2s : 2 ∣ n / 2 ^ padicValNat 2 n := dvd_trans (dvd_mul_left 2 2) hr2s
    have hmul : 2 ^ (padicValNat 2 n + 1) ∣ n := by
      calc 2 ^ (padicValNat 2 n + 1)
          = 2 ^ padicValNat 2 n * 2 := pow_succ _ _
        _ ∣ 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) := mul_dvd_mul_left _ h2s
        _ = n := Nat.mul_div_cancel' hd2
    have hle := (padicValNat_dvd_iff_le hpos.ne').mp hmul
    omega
  have hr2n : r ^ 2 ∣ n := by
    rw [pow_two]
    exact hr2s.trans (Nat.div_dvd_of_dvd hd2)
  have hrn : r ∣ n := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hr2n
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hrp, hrn, hpos.ne'⟩, hr2,
    (hrp.pow_dvd_iff_le_factorization hpos.ne').mp hr2n⟩

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2.H1 := by
  have hq_facts (q : ℕ) (hq : q.Prime) (h3 : 3 < q) (hc : ordCompl[2] (1 + q) = 1) :
      q % 8 = 7 ∧ q % 3 = 1 := by
    have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hc, mul_one] at hm
    set v := (1 + q).factorization 2
    have hv3 : 3 ≤ v := by
      by_contra h
      have : v ≤ 2 := by omega
      interval_cases v <;> omega
    have h8 : 8 ∣ 1 + q := hm ▸ (by decide : 8 ∣ 2 ^ 3).trans (pow_dvd_pow 2 hv3)
    have hn3 : ¬ 3 ∣ 1 + q := fun h => by
      have := Nat.prime_three.dvd_of_dvd_pow (hm.symm ▸ h); omega
    have hq3 : ¬ 3 ∣ q := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h; omega
    omega
  have hodd (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2 ^ a + 1) (ha : ¬ Even a) :
      p % 8 = 1 ∨ p % 8 = 3 := by
    have : Fact p.Prime := ⟨hp⟩
    have h0 : (2 : ZMod p) ^ a + 1 = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hd
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp ha
    exact (ZMod.exists_sq_eq_neg_two_iff hp2).mp ⟨2 ^ (k + 1), by linear_combination (-2 : ZMod p) * h0⟩
  refine ⟨hq_facts, fun p a hp h8 hd => ?_, fun p q a hp hq h3 hc hpq => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    by_cases ha : Even a
    · obtain ⟨k, rfl⟩ := ha
      have h0 : (2 : ZMod p) ^ (k + k) + 1 = 0 := by
        simpa using (ZMod.natCast_eq_zero_iff (2 ^ (k + k) + 1) p).mpr hd
      have := ZMod.exists_sq_eq_neg_one_iff.mp ⟨2 ^ k, by linear_combination (-1 : ZMod p) * h0⟩
      omega
    · have := hodd p a hp (by omega) hd ha; omega
  · obtain ⟨h7, h1⟩ := hq_facts q hq h3 hc
    refine ⟨by omega, by omega, fun hd => by_contra fun ha => ?_⟩
    have := hodd p a hp (by omega) hd ha; omega

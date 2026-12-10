import OMAStatements.S_oeis_a062647

open OMA.S_oeis_a062647

namespace OMA.P_oeis_a062647

lemma gap_lt_succ (a : ℕ) : gap a < gap (a + 1) := by
  unfold gap
  have h1 : 80 ^ a ≤ 81 ^ a := Nat.pow_le_pow_left (by norm_num) a
  have h2 : 1 ≤ 81 ^ a := Nat.one_le_pow _ _ (by norm_num)
  rw [pow_succ, pow_succ]
  omega

lemma gap_strictMono : StrictMono gap := strictMono_nat_of_lt_succ gap_lt_succ

end OMA.P_oeis_a062647

open OMA.P_oeis_a062647 in
theorem OMA.solution : type_of% @OMA.S_oeis_a062647.main := by
  intro k p hg hp hdvd
  have hpg : p = gap k := (Nat.prime_dvd_prime_iff_eq hp hg).mp hdvd
  have g0 : gap 0 = 0 := by decide
  have g1 : gap 1 = 1 := by decide
  have g2 : gap 2 = 161 := by decide
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · rw [g0] at hg; exact absurd hg Nat.not_prime_zero
      · rw [g1] at hg; exact absurd hg Nat.not_prime_one
    · exact h
  have hkp : k.Prime := by
    by_contra hnp
    obtain ⟨a, ⟨b, hb⟩, ha2, hak⟩ := Nat.exists_dvd_of_not_prime2 hk2 hnp
    have hd : gap a ∣ gap k := by
      unfold gap
      rw [hb, pow_mul, pow_mul]
      exact Nat.sub_dvd_pow_sub_pow _ _ _
    rcases (Nat.dvd_prime hg).mp hd with h | h
    · have : gap 2 ≤ gap a := gap_strictMono.monotone ha2
      omega
    · exact absurd h (gap_strictMono.injective.ne (by omega))
  have hk2' : k ≠ 2 := by
    rintro rfl; rw [g2] at hg; norm_num at hg
  have hbig : 161 < gap k := by
    rw [← g2]; exact gap_strictMono (by omega)
  have hodd : Odd (gap k) := hg.odd_of_ne_two (by omega)
  have h2 : 2 ∣ gap k - 1 := by
    obtain ⟨t, ht⟩ := hodd; exact ⟨t, by omega⟩
  have hkd : k ∣ gap k - 1 := by
    haveI := Fact.mk hkp
    rw [← ZMod.natCast_eq_zero_iff]
    have hle : 80 ^ k ≤ 81 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have hge : 1 ≤ gap k := by omega
    unfold gap at hge ⊢
    rw [Nat.cast_sub hge, Nat.cast_sub hle]
    push_cast
    rw [ZMod.pow_card, ZMod.pow_card]
    ring
  have hcop : Nat.Coprime 2 k := (Nat.coprime_primes Nat.prime_two hkp).mpr (Ne.symm hk2')
  have h2k : 2 * k ∣ gap k - 1 := hcop.mul_dvd_of_dvd_of_dvd h2 hkd
  obtain ⟨n, hn⟩ := h2k
  refine ⟨n, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, mul_zero] at hn; omega
    · exact h
  · rw [hpg]
    have : gap k = (gap k - 1) + 1 := by omega
    rw [this, hn]
    ring

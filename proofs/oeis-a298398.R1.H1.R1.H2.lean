import OMAReductions.R_oeis_a298398_R1_H1_R1

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_oeis_a298398_R1_H1_R1.H2 := by
  intro b t N hb ht hbt
  have ht1 : 1 < t := by
    obtain ⟨j, rfl⟩ := ht
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; norm_num at hbt; rw [Nat.mod_one] at hbt; exact absurd hbt (by decide)
    · omega
  have hmod : b ≡ 1 [MOD t] := by
    unfold Nat.ModEq; rw [hbt, Nat.mod_eq_of_lt ht1]
  have hpow : b ^ N ≡ 1 [MOD t] := by simpa using hmod.pow N
  have hpos : 1 ≤ b ^ N := Nat.one_le_pow _ _ hb.pos
  have hdvd : t ∣ b ^ N - 1 := (Nat.modEq_iff_dvd' hpos).mp hpow.symm
  obtain ⟨k, hk⟩ := hb.pow (n := N)
  have hk' : (b ^ N + 1) / 2 - 1 = k := by omega
  have h2k : b ^ N - 1 = 2 * k := by omega
  rw [hk']
  rw [h2k] at hdvd
  have hnd : ¬ 2 ∣ t := by
    have := Nat.odd_iff.mp ht
    omega
  have hc : Nat.Coprime t 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd |>.symm
  exact hc.dvd_of_dvd_mul_left hdvd

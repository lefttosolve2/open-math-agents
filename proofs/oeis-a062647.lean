import OMAStatements.S_oeis_a062647

open OMA.S_oeis_a062647

private theorem gapMono : StrictMono gap := by
  apply strictMono_nat_of_lt_succ
  intro k
  have he : (80 : ℕ) ^ k ≤ 81 ^ k := Nat.pow_le_pow_left (by decide) _
  have hh : 0 < (80 : ℕ) ^ k := by positivity
  unfold gap
  rw [pow_succ' (81 : ℕ), pow_succ' (80 : ℕ)]
  omega

private theorem exponentPrime {k : ℕ} (h : (gap k).Prime) : k.Prime ∧ k ≠ 2 := by
  have hk : 2 < k := by
    by_contra! hn
    interval_cases k
    · exact Nat.not_prime_zero h
    · exact Nat.not_prime_one h
    · have h161 : (161 : ℕ).Prime := h
      exact (h161.eq_one_or_self_of_dvd 7 (by decide)).elim (by decide) (by decide)
  refine ⟨Nat.prime_def_lt'.mpr ⟨by omega, ?_⟩, by omega⟩
  intro d hd hlt hdvd
  have hdiv' : gap d ∣ gap k :=
    Nat.pow_sub_pow_dvd_pow_sub_pow 81 80 hdvd
  have hgt : 1 < gap d := by
    have h1 : gap 1 = 1 := by decide
    exact h1 ▸ gapMono (show 1 < d by omega)
  exact (h.eq_one_or_self_of_dvd _ hdiv').elim (by omega) (gapMono hlt).ne

private theorem congrPowers {k p : ℕ} (hd : p ∣ gap k) :
    (81 : ZMod p) ^ k = (80 : ZMod p) ^ k := by
  have hc : ((gap k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  unfold gap at hc
  rw [Nat.cast_sub (Nat.pow_le_pow_left (by decide) _), Nat.cast_pow, Nat.cast_pow] at hc
  exact sub_eq_zero.mp hc

private theorem twoPowers (k : ℕ) (hk : 0 < k) :
    (81 : ZMod 2) ^ k ≠ (80 : ZMod 2) ^ k := by
  have h1 : (81 : ZMod 2) = 1 := by decide
  have h0 : (80 : ZMod 2) = 0 := by decide
  rw [h1, h0, one_pow, zero_pow hk.ne']
  exact one_ne_zero

theorem OMA.solution : type_of% @OMA.S_oeis_a062647.main := by
  intro k p h hp hd
  obtain ⟨hk, hk2⟩ := exponentPrime h
  have hEq := congrPowers hd
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact twoPowers k hk.pos hEq
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact k.Prime := ⟨hk⟩
  have hdiff : (81 : ZMod p) - 80 = 1 := by ring
  have h80 : (80 : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hk.ne_zero] at hEq
    have h81 : (81 : ZMod p) = 0 := by
      by_contra hn
      exact (pow_ne_zero _ hn) hEq
    rw [h0, h81, sub_zero] at hdiff
    exact zero_ne_one hdiff
  let r : ZMod p := 81 / 80
  have hrpow : r ^ k = 1 := by
    unfold r
    rw [div_pow, hEq, div_self (pow_ne_zero _ h80)]
  have hrne : r ≠ 1 := by
    intro h1
    have e : (81 : ZMod p) = 80 := by
      simpa using (div_eq_iff h80).mp h1
    rw [e, sub_self] at hdiff
    exact zero_ne_one hdiff
  have hr0 : r ≠ 0 := by
    rintro h0
    rw [h0, zero_pow hk.ne_zero] at hrpow
    exact zero_ne_one hrpow
  have hkdiv : k ∣ p - 1 := by
    simpa only [orderOf_eq_prime hrpow hrne] using ZMod.orderOf_dvd_card_sub_one hr0
  have hpeven : 2 ∣ p - 1 := by
    have := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
    omega
  have hc : Nat.Coprime 2 k := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    have := (Nat.Prime.mod_two_eq_one_iff_ne_two hk).mpr hk2
    omega
  obtain ⟨n, hn⟩ := hc.mul_dvd_of_dvd_of_dvd hpeven hkdiv
  refine ⟨n, Nat.pos_of_ne_zero (by rintro rfl; simp at hn; have := hp.two_le; omega), ?_⟩
  rw [mul_right_comm 2 n k]
  have := hp.two_le
  omega

import OMAReductions.R_oeis_a350085_R1

-- Proof of oeis-a350085.R1.H1: for every odd M >= 3 (in particular (r^(e-1) * (r-1)) / 2
-- with r prime, r % 4 = 3), there exists a totient k > 1 such that M * k is a nontotient.

namespace OMA.Proof_oeis_a350085_R1_H1

open OMA.S_oeis_a350085

private lemma extract_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → ∃ e m : ℕ, n = p ^ e * m ∧ ¬ p ∣ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    by_cases hdvd : p ∣ n
    · obtain ⟨n', rfl⟩ := hdvd
      have hp2 : 2 ≤ p := hp.two_le
      have hn'1 : 1 ≤ n' := by nlinarith
      have hn'_lt : n' < p * n' := by nlinarith
      obtain ⟨e', m, heq, hndvd⟩ := ih n' hn'_lt hn'1
      exact ⟨e' + 1, m, by rw [heq, pow_succ']; ring, hndvd⟩
    · exact ⟨0, n, by simp, hdvd⟩

private lemma pow_mod2_of_odd {x n : ℕ} (hx : x % 2 = 1) : x ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hx]

private lemma odd_ge_three_not_totient {m : ℕ} (hm3 : 3 ≤ m) (hodd : m % 2 = 1) :
    ¬ IsTotient m := by
  rintro ⟨x, hx⟩
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ 2 < x by omega) with rfl | rfl | rfl | hgt2
  · simp at hx; omega
  · simp at hx; omega
  · have h2 : Nat.totient 2 = 1 := by decide
    omega
  · have hev : Even (Nat.totient x) := Nat.totient_even hgt2
    rw [hx, Nat.even_iff] at hev
    omega

private lemma totient_eq_two_mul_odd {m x : ℕ} (hm3 : 3 ≤ m) (hm_odd : m % 2 = 1)
    (hx_tot : Nat.totient x = 2 * m) :
    ∃ p b : ℕ, p.Prime ∧ p % 4 = 3 ∧ 1 ≤ b ∧ 2 * m = p ^ (b - 1) * (p - 1) := by
  have hx1 : 1 ≤ x := by
    rcases eq_or_lt_of_le (Nat.zero_le x) with rfl | hpos
    · simp at hx_tot; omega
    · omega
  obtain ⟨a, y, hxy, hndvd2⟩ := extract_prime_pow Nat.prime_two x hx1
  have hy1 : 1 ≤ y := by
    rcases y with _ | y'
    · simp at hxy; omega
    · omega
  have hy_odd : y % 2 = 1 := by omega
  have hcop2 : (2 ^ a).Coprime y :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd2).pow_left a
  have htot_split : Nat.totient x = Nat.totient (2 ^ a) * Nat.totient y := by
    rw [hxy, Nat.totient_mul hcop2]
  have ha_le1 : a = 0 ∨ a = 1 := by
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | rfl | ha3
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      have ht4 : Nat.totient (2 ^ 2) = 2 := by decide
      rw [ht4] at htot_split
      have htot_y : Nat.totient y = m := by omega
      exact odd_ge_three_not_totient hm3 hm_odd ⟨y, htot_y⟩
    · exfalso
      have ht2a : Nat.totient (2 ^ a) = 2 ^ (a - 1) := by
        rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
        simp
      have h4_dvd_pow : 4 ∣ 2 ^ (a - 1) := ⟨2 ^ (a - 3), by
        have heq_a : a - 1 = 2 + (a - 3) := by omega
        rw [heq_a, pow_add]
        ring⟩
      have h4_dvd_tot : 4 ∣ 2 * m := by
        rw [← hx_tot, htot_split, ht2a]
        exact dvd_mul_of_dvd_left h4_dvd_pow _
      obtain ⟨q, hq⟩ := h4_dvd_tot
      omega
  have htot_2a : Nat.totient (2 ^ a) = 1 := by
    rcases ha_le1 with rfl | rfl <;> decide
  have hy_tot : Nat.totient y = 2 * m := by
    rw [htot_2a, one_mul] at htot_split
    omega
  have hy_gt1 : 1 < y := by
    rcases eq_or_lt_of_le hy1 with rfl | hgt1
    · simp at hy_tot; omega
    · exact hgt1
  set p := y.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ y := Nat.minFac_dvd y
  have hp_odd : p % 2 = 1 := by
    obtain ⟨u, hu⟩ := hp_dvd
    by_contra hev
    have hp0 : p % 2 = 0 := by omega
    rw [hu, Nat.mul_mod, hp0, zero_mul] at hy_odd
    omega
  obtain ⟨b, z, hypz, hndvd_p⟩ := extract_prime_pow hp y hy1
  have hb1 : 1 ≤ b := by
    rcases b with _ | b'
    · simp at hypz; exact False.elim (hndvd_p (hypz ▸ hp_dvd))
    · omega
  have hz1 : 1 ≤ z := by
    rcases z with _ | z'
    · simp at hypz; omega
    · omega
  have hz_odd : z % 2 = 1 := by
    by_contra hev
    have hz0 : z % 2 = 0 := by omega
    rw [hypz, Nat.mul_mod, hz0, mul_zero] at hy_odd
    omega
  have hcop_pz : (p ^ b).Coprime z := (hp.coprime_iff_not_dvd.mpr hndvd_p).pow_left b
  have hy_split : 2 * m = (p ^ (b - 1) * (p - 1)) * Nat.totient z := by
    rw [← hy_tot, hypz, Nat.totient_mul hcop_pz, Nat.totient_prime_pow hp hb1]
  have hz_eq1 : z = 1 := by
    by_contra hzne1
    have hz_gt2 : 2 < z := by omega
    have htz_ev : Even (Nat.totient z) := Nat.totient_even hz_gt2
    obtain ⟨uz, huz⟩ := htz_ev
    have hp1_ev : 2 ∣ p - 1 := ⟨(p - 1) / 2, by omega⟩
    obtain ⟨up, hup⟩ := hp1_ev
    have h4 : 4 ∣ 2 * m := ⟨p ^ (b - 1) * up * uz, by
      rw [hy_split, hup, huz]
      ring⟩
    obtain ⟨q, hq⟩ := h4
    omega
  rw [hz_eq1, Nat.totient_one, mul_one] at hy_split
  have hp_mod4 : p % 4 = 3 := by
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hm1 | hm3_p
    · exfalso
      have h4_p1 : 4 ∣ p - 1 := ⟨(p - 1) / 4, by omega⟩
      obtain ⟨w, hw⟩ := h4_p1
      have h4 : 4 ∣ 2 * m := ⟨p ^ (b - 1) * w, by rw [hy_split, hw]; ring⟩
      obtain ⟨q, hq⟩ := h4
      omega
    · exact hm3_p
  exact ⟨p, b, hp, hp_mod4, hb1, hy_split⟩

private lemma exists_witness_with_prime {M q : ℕ} (hM3 : 3 ≤ M) (hModd : M % 2 = 1)
    (hq : q.Prime) (hq4 : q % 4 = 3) (hnotdvd : ∀ b : ℕ, ¬ M ∣ q ^ b) :
    ∃ k : ℕ, 1 < k ∧ IsTotient k ∧ ¬ IsTotient (M * k) := by
  set hq_half : ℕ := (q - 1) / 2
  have hq_sub : q - 1 = 2 * hq_half := by omega
  have hq_half_pos : 1 ≤ hq_half := by omega
  have hq_half_odd : hq_half % 2 = 1 := by omega
  set A : ℕ := M * hq_half
  have hA3 : 3 ≤ A := by
    change 3 ≤ M * hq_half
    nlinarith
  have hA_odd : A % 2 = 1 := by
    change (M * hq_half) % 2 = 1
    rw [Nat.mul_mod, hModd, hq_half_odd]
  have h2A : 2 * A = M * (q - 1) := by
    change 2 * (M * hq_half) = M * (q - 1)
    rw [hq_sub]
    ring
  have hq3 : 3 ≤ q := by omega
  set c : ℕ := 2 * A * q + 1
  have hc_ge : 19 ≤ c := by
    change 19 ≤ 2 * A * q + 1
    nlinarith
  set l : ℕ := c.minFac
  have hl : l.Prime := Nat.minFac_prime (by omega)
  have hl_dvd_c : l ∣ c := Nat.minFac_dvd c
  have hl_ndvd_q : ¬ l ∣ q := by
    intro hdiv
    have h1 : l ∣ 2 * A * q := dvd_mul_of_dvd_right hdiv (2 * A)
    have h2 : l ∣ 1 := (Nat.dvd_add_right h1).mp hl_dvd_c
    exact hl.not_dvd_one h2
  have hcop_ql : q.Coprime l := (hl.coprime_iff_not_dvd.mpr hl_ndvd_q).symm
  have hflt : q ^ (l - 1) ≡ 1 [MOD l] := by
    have h := Nat.ModEq.pow_totient hcop_ql
    rwa [Nat.totient_prime hl] at h
  set j : ℕ := A + 1
  set t : ℕ := 1 + j * (l - 1)
  have hl2 : 2 ≤ l := hl.two_le
  have ht_ge2 : 2 ≤ t := by
    have : 1 ≤ j * (l - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hA_lt_t : A < t := by
    have : j ≤ j * (l - 1) := Nat.le_mul_of_pos_right j (by omega)
    omega
  have ht_lt_qt : t < q ^ t := Nat.lt_pow_self hq.one_lt
  have hA_lt_qt : A < q ^ t := lt_trans hA_lt_t ht_lt_qt
  have hq_lt_qt : q < q ^ t := by
    calc
      q = q ^ 1 := (pow_one q).symm
      _ < q ^ t := Nat.pow_lt_pow_right hq.one_lt (by omega)
  have hqt_mod : q ^ t ≡ q [MOD l] := by
    have hpow : (q ^ (l - 1)) ^ j ≡ 1 ^ j [MOD l] := hflt.pow j
    rw [one_pow, ← pow_mul, mul_comm (l - 1) j] at hpow
    have hmul : q * q ^ (j * (l - 1)) ≡ q * 1 [MOD l] := hpow.mul_left q
    rw [mul_one, ← pow_succ'] at hmul
    simpa [t, add_comm] using hmul
  have hl_dvd_target : l ∣ 2 * A * q ^ t + 1 := by
    have h1 : 2 * A * q ^ t + 1 ≡ 2 * A * q + 1 [MOD l] :=
      (hqt_mod.mul_left (2 * A)).add_right 1
    have h2 : c % l = 0 := Nat.mod_eq_zero_of_dvd hl_dvd_c
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq, c, h2] using h1)
  have hl_lt_target : l < 2 * A * q ^ t + 1 := by
    have hle : l ≤ c := Nat.le_of_dvd (by omega) hl_dvd_c
    have hlt : c < 2 * A * q ^ t + 1 := by
      change 2 * A * q + 1 < 2 * A * q ^ t + 1
      nlinarith
    exact lt_of_le_of_lt hle hlt
  set k : ℕ := q ^ t * (q - 1)
  have hk_gt1 : 1 < k := by
    change 1 < q ^ t * (q - 1)
    have : 2 ≤ q - 1 := by omega
    nlinarith
  have hk_tot : IsTotient k := by
    refine ⟨q ^ (t + 1), ?_⟩
    rw [Nat.totient_prime_pow hq (by omega)]
    simp [k]
  have hMk : M * k = 2 * (A * q ^ t) := by
    change M * (q ^ t * (q - 1)) = 2 * (A * q ^ t)
    calc
      M * (q ^ t * (q - 1)) = (M * (q - 1)) * q ^ t := by ring
      _ = (2 * A) * q ^ t := by rw [← h2A]
      _ = 2 * (A * q ^ t) := by ring
  refine ⟨k, hk_gt1, hk_tot, ?_⟩
  rintro ⟨x, hx⟩
  rw [hMk] at hx
  have hAqt_ge3 : 3 ≤ A * q ^ t := by nlinarith
  have hAqt_odd : (A * q ^ t) % 2 = 1 := by
    rw [Nat.mul_mod, hA_odd, pow_mod2_of_odd (by omega)]
  obtain ⟨p, b, hp, hp4, hb1, heq⟩ := totient_eq_two_mul_odd hAqt_ge3 hAqt_odd hx
  by_cases hpq : p = q
  · rw [hpq] at heq
    have heq' : M * q ^ t * (q - 1) = q ^ (b - 1) * (q - 1) := by
      calc
        M * q ^ t * (q - 1) = (M * (q - 1)) * q ^ t := by ring
        _ = 2 * (A * q ^ t) := by rw [← h2A]; ring
        _ = q ^ (b - 1) * (q - 1) := heq
    have hcancel : M * q ^ t = q ^ (b - 1) :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) heq'
    exact hnotdvd (b - 1) ⟨q ^ t, hcancel.symm⟩
  · by_cases hb_eq1 : b = 1
    · subst hb_eq1
      simp only [Nat.sub_self, pow_zero, one_mul] at heq
      have hp_eq : p = 2 * A * q ^ t + 1 := by
        have hp2 := hp.two_le
        have : 2 * (A * q ^ t) = 2 * A * q ^ t := by ring
        omega
      rw [← hp_eq] at hl_dvd_target hl_lt_target
      rcases (Nat.dvd_prime hp).mp hl_dvd_target with hl1 | hlp
      · exact hl.ne_one hl1
      · omega
    · have hb_ge2 : 2 ≤ b := by omega
      have hqt_dvd : q ^ t ∣ p ^ (b - 1) * (p - 1) := ⟨2 * A, by linarith⟩
      have hcop_qp : q.Coprime p :=
        hq.coprime_iff_not_dvd.mpr fun hdiv =>
          hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv).symm
      have hcop_pow : (q ^ t).Coprime (p ^ (b - 1)) := (hcop_qp.pow_left t).pow_right (b - 1)
      have hqt_dvd_p1 : q ^ t ∣ p - 1 := hcop_pow.dvd_of_dvd_mul_left hqt_dvd
      have hqt_lt_p : q ^ t < p := by
        have hle := Nat.le_of_dvd (by omega : 0 < p - 1) hqt_dvd_p1
        omega
      have hp_dvd_pb : p ∣ p ^ (b - 1) := dvd_pow_self p (by omega)
      have hp_dvd_lhs : p ∣ 2 * (A * q ^ t) := by
        rw [heq]
        exact dvd_mul_of_dvd_left hp_dvd_pb (p - 1)
      have hp_dvd_A : p ∣ A := by
        rcases hp.dvd_mul.mp hp_dvd_lhs with hp2 | hpAqt
        · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
          omega
        · rcases hp.dvd_mul.mp hpAqt with hpA | hpqt
          · exact hpA
          · have hp_dvd_q : p ∣ q := hp.dvd_of_dvd_pow hpqt
            exact False.elim (hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hp_dvd_q))
      have hp_le_A : p ≤ A := Nat.le_of_dvd (by omega) hp_dvd_A
      omega

private lemma exists_witness_of_odd {M : ℕ} (hM3 : 3 ≤ M) (hModd : M % 2 = 1) :
    ∃ k : ℕ, 1 < k ∧ IsTotient k ∧ ¬ IsTotient (M * k) := by
  by_cases h3 : 3 ∣ M
  · refine exists_witness_with_prime hM3 hModd (by decide : Nat.Prime 7) (by decide) ?_
    intro b hdiv
    have h37b : 3 ∣ 7 ^ b := dvd_trans h3 hdiv
    have h37 : 3 ∣ 7 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h37b
    exact (by decide : ¬ 3 ∣ 7) h37
  · refine exists_witness_with_prime hM3 hModd (by decide : Nat.Prime 3) (by decide) ?_
    intro b hdiv
    have hp : M.minFac.Prime := Nat.minFac_prime (by omega)
    have hmdvd : M.minFac ∣ 3 ^ b := dvd_trans (Nat.minFac_dvd M) hdiv
    have hm3 : M.minFac ∣ 3 := hp.dvd_of_dvd_pow hmdvd
    have hmeq : M.minFac = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hm3
    exact h3 (hmeq ▸ Nat.minFac_dvd M)

end OMA.Proof_oeis_a350085_R1_H1

open OMA.Proof_oeis_a350085_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a350085_R1.H1 := by
  intro r e hr hr4 he1 hm3
  set M := (r ^ (e - 1) * (r - 1)) / 2
  have hr_odd : r % 2 = 1 := by omega
  have hpow_odd : r ^ (e - 1) % 2 = 1 := by
    induction (e - 1) with
    | zero => rfl
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hr_odd]
  have hr1_half_odd : ((r - 1) / 2) % 2 = 1 := by omega
  have hM_eq : M = r ^ (e - 1) * ((r - 1) / 2) := by
    unfold M
    have hr1_eq : r - 1 = 2 * ((r - 1) / 2) := by omega
    conv_lhs => rw [hr1_eq]
    rw [show r ^ (e - 1) * (2 * ((r - 1) / 2)) =
      2 * (r ^ (e - 1) * ((r - 1) / 2)) by ring,
      Nat.mul_div_right _ (by omega)]
  have hM_odd : M % 2 = 1 := by
    rw [hM_eq, Nat.mul_mod, hpow_odd, hr1_half_odd]
  exact exists_witness_of_odd hm3 hM_odd

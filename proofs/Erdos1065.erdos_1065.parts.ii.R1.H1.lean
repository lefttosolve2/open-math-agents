import OMAReductions.R_Erdos1065_erdos_1065_parts_ii_R1

-- Credit: @Oceanswave
/-! Deterministic `{2, 3}`-free-part `(p - 1) / (2 ^ v₂ * 3 ^ v₃)` witness reconstruction
eliminating `∃ q k l` (`Erdos1065.erdos_1065.parts.ii.R1.H1`). -/

theorem OMA.solution : OMA.R_Erdos1065_erdos_1065_parts_ii_R1.H1 := by
  intro h2
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, hpN, hp5, hp, ht⟩ := h2 (N + 1)
  let m := (p - 1).factorization 2
  let r := (p - 1).factorization 3
  let t := (p - 1) / (2 ^ m * 3 ^ r)
  have h2m_dvd : 2 ^ m ∣ p - 1 := Nat.ordProj_dvd (p - 1) 2
  have h3r_dvd : 3 ^ r ∣ p - 1 := Nat.ordProj_dvd (p - 1) 3
  have hcop : Nat.Coprime (2 ^ m) (3 ^ r) :=
    (by decide : Nat.Coprime 2 3).pow m r
  have h23_dvd : 2 ^ m * 3 ^ r ∣ p - 1 := hcop.mul_dvd_of_dvd_of_dvd h2m_dvd h3r_dvd
  have hmul : 2 ^ m * 3 ^ r * t = p - 1 := Nat.mul_div_cancel' h23_dvd
  refine ⟨p, ?_, by omega⟩
  rcases ht with ht1 | ht_prime
  · change t = 1 at ht1
    have hpm : 2 ^ m * 3 ^ r = p - 1 := by rw [ht1, mul_one] at hmul; exact hmul
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm1 : m ≤ 1 := by omega
        have hle : 2 ^ m ≤ 2 := by
          calc 2 ^ m ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hm1
          _ = 2 := by norm_num
        rw [hr0, pow_zero, mul_one] at hpm
        omega
      refine ⟨2, m - 1, 0, hp, Nat.prime_two, ?_⟩
      have hpow : 2 ^ (m - 1) * 3 ^ 0 * 2 = 2 ^ m * 3 ^ 0 := by
        rw [pow_zero, mul_one, mul_one, ← pow_succ, show m - 1 + 1 = m by omega]
      rw [hr0] at hpm
      omega
    · refine ⟨3, m, r - 1, hp, Nat.prime_three, ?_⟩
      have hpow : 2 ^ m * 3 ^ (r - 1) * 3 = 2 ^ m * 3 ^ r := by
        rw [mul_assoc, ← pow_succ, show r - 1 + 1 = r by omega]
      omega
  · refine ⟨t, m, r, hp, ht_prime, ?_⟩
    omega

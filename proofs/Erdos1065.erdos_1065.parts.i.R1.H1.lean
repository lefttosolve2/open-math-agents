import OMAReductions.R_Erdos1065_erdos_1065_parts_i_R1

-- Credit: @Oceanswave
/-! Deterministic odd-part `(p - 1) / 2 ^ v₂(p - 1)` witness reconstruction eliminating `∃ q k`
(`Erdos1065.erdos_1065.parts.i.R1.H1`). -/

theorem OMA.solution : OMA.R_Erdos1065_erdos_1065_parts_i_R1.H1 := by
  intro h2
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, hpN, hp5, hp, ht⟩ := h2 (N + 1)
  let m := (p - 1).factorization 2
  let t := (p - 1) / 2 ^ m
  have h2m_dvd : 2 ^ m ∣ p - 1 := Nat.ordProj_dvd (p - 1) 2
  have hmul : 2 ^ m * t = p - 1 := Nat.mul_div_cancel' h2m_dvd
  refine ⟨p, ?_, by omega⟩
  rcases ht with ht1 | ht_prime
  · change t = 1 at ht1
    have hpm : 2 ^ m = p - 1 := by rw [ht1, mul_one] at hmul; exact hmul
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m ≤ 1 := by omega
      have hle : 2 ^ m ≤ 2 := by
        calc 2 ^ m ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hm1
        _ = 2 := by norm_num
      omega
    refine ⟨2, m - 1, hp, Nat.prime_two, ?_⟩
    have hpow : 2 ^ (m - 1) * 2 = 2 ^ m := by
      rw [← pow_succ, show m - 1 + 1 = m by omega]
    omega
  · refine ⟨t, m, hp, ht_prime, ?_⟩
    omega

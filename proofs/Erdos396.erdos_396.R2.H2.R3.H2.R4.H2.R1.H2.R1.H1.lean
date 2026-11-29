import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R1.H2.R1.H1: hypothesis H1 of reduction
-- Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R1.H2.R1
-- Credit: @theopavlove
-- H1 := ∀ n p i s : ℕ, 0 < p → i < p → i ≤ n → p ∣ n - i →
--     p ≤ 2 * ((((n - i) / p) / p ^ s) % p) → p ^ (s + 2) ≤ 2 * (n % p ^ (s + 2))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1.H1 := by
  intro n p i s hp hip hin hdvd hdigit
  obtain ⟨t, ht⟩ := hdvd
  have hteq : (n - i) / p = t := Nat.div_eq_of_eq_mul_right hp ht
  rw [hteq] at hdigit
  have hn : n = p * t + i := by rw [← ht]; omega
  have hdlt : t / p ^ s % p < p := Nat.mod_lt _ hp
  have hp2 : 2 ≤ p := by omega
  have hpows : 0 < p ^ s := pow_pos hp s
  have hpows1 : 0 < p ^ (s + 1) := pow_pos hp (s + 1)
  have hps : p ^ (s + 1) = p * p ^ s := Nat.pow_succ'
  have hpow2 : p ^ (s + 2) = p * p ^ (s + 1) := Nat.pow_succ'
  -- digit split: t % p^(s+1) = t % p^s + p^s * (t / p^s % p)
  have hsplit : t % p ^ (s + 1) = t % p ^ s + p ^ s * (t / p ^ s % p) := by
    have h1 : p ^ s * (t / p ^ s) + t % p ^ s = t := Nat.div_add_mod t _
    have h2 : p * (t / p ^ s / p) + t / p ^ s % p = t / p ^ s := Nat.div_add_mod _ _
    have hA : p ^ s * (t / p ^ s) = p ^ s * (p * (t / p ^ s / p) + t / p ^ s % p) := by rw [h2]
    have hteq2 : t = (t % p ^ s + p ^ s * (t / p ^ s % p)) + p ^ (s + 1) * (t / p ^ s / p) := by
      calc t = p ^ s * (t / p ^ s) + t % p ^ s := h1.symm
        _ = p ^ s * (p * (t / p ^ s / p) + t / p ^ s % p) + t % p ^ s := by rw [hA]
        _ = (t % p ^ s + p ^ s * (t / p ^ s % p)) + p ^ (s + 1) * (t / p ^ s / p) := by
            rw [hps]; ring
    have hXlt : t % p ^ s + p ^ s * (t / p ^ s % p) < p ^ (s + 1) := by
      have hm' : t % p ^ s < p ^ s := Nat.mod_lt _ hpows
      have hA' : t % p ^ s + 1 ≤ p ^ s := Nat.succ_le_of_lt hm'
      have hB : p ^ s * ((t / p ^ s % p) + 1) ≤ p ^ s * p :=
        Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hdlt)
      have hstep : t % p ^ s + p ^ s * (t / p ^ s % p) + 1 ≤ p ^ s * ((t / p ^ s % p) + 1) := by
        calc t % p ^ s + p ^ s * (t / p ^ s % p) + 1
            = (t % p ^ s + 1) + p ^ s * (t / p ^ s % p) := by ring
          _ ≤ p ^ s + p ^ s * (t / p ^ s % p) := Nat.add_le_add_right hA' _
          _ = p ^ s * ((t / p ^ s % p) + 1) := by ring
      have hD : p ^ s * p = p ^ (s + 1) := by rw [hps]; ring
      rw [← hD]
      exact Nat.lt_of_succ_le (hstep.trans hB)
    have hmodX : ((t % p ^ s + p ^ s * (t / p ^ s % p)) + p ^ (s + 1) * (t / p ^ s / p)) % p ^ (s + 1)
        = t % p ^ s + p ^ s * (t / p ^ s % p) := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hXlt]
    calc t % p ^ (s + 1)
        = ((t % p ^ s + p ^ s * (t / p ^ s % p)) + p ^ (s + 1) * (t / p ^ s / p)) % p ^ (s + 1) := by
          rw [← hteq2]
      _ = t % p ^ s + p ^ s * (t / p ^ s % p) := hmodX
  have hXle : p ^ s * (t / p ^ s % p) ≤ t % p ^ (s + 1) := by
    rw [hsplit]
    exact Nat.le_add_left _ _
  -- outer: n % p^(s+2) = i + p * (t % p^(s+1))
  have hteq3 : t = p ^ (s + 1) * (t / p ^ (s + 1)) + t % p ^ (s + 1) :=
    (Nat.div_add_mod t (p ^ (s + 1))).symm
  have hRlt : t % p ^ (s + 1) < p ^ (s + 1) := Nat.mod_lt _ hpows1
  have h3 : i + 1 ≤ p := Nat.succ_le_of_lt hip
  have hA2 : i + p * (t % p ^ (s + 1)) + 1 ≤ p * ((t % p ^ (s + 1)) + 1) := by
    calc i + p * (t % p ^ (s + 1)) + 1 = (i + 1) + p * (t % p ^ (s + 1)) := by ring
      _ ≤ p + p * (t % p ^ (s + 1)) := Nat.add_le_add_right h3 _
      _ = p * ((t % p ^ (s + 1)) + 1) := by ring
  have hB2 : p * ((t % p ^ (s + 1)) + 1) ≤ p * p ^ (s + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hRlt)
  have hlt2 : i + p * (t % p ^ (s + 1)) < p * p ^ (s + 1) := Nat.lt_of_succ_le (hA2.trans hB2)
  have hmodX2 : (i + p * (t % p ^ (s + 1)) + p * p ^ (s + 1) * (t / p ^ (s + 1))) % (p * p ^ (s + 1))
      = i + p * (t % p ^ (s + 1)) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
  have hteq4 : n = i + p * (t % p ^ (s + 1)) + p * p ^ (s + 1) * (t / p ^ (s + 1)) := by
    calc n = p * t + i := hn
      _ = p * (p ^ (s + 1) * (t / p ^ (s + 1)) + t % p ^ (s + 1)) + i := by rw [← hteq3]
      _ = i + p * (t % p ^ (s + 1)) + p * p ^ (s + 1) * (t / p ^ (s + 1)) := by ring
  have hmod : n % p ^ (s + 2) = i + p * (t % p ^ (s + 1)) := by
    rw [hpow2]
    calc n % (p * p ^ (s + 1))
        = (i + p * (t % p ^ (s + 1)) + p * p ^ (s + 1) * (t / p ^ (s + 1))) % (p * p ^ (s + 1)) := by
          rw [← hteq4]
      _ = i + p * (t % p ^ (s + 1)) := hmodX2
  rw [hmod]
  -- final chain: p^(s+2) = p*p^(s+1) = p*(p*p^s) <= p*(2*(p^s*d)) <= 2*(p*r) <= 2*(i+p*r)
  have hkey : p * p ^ s ≤ 2 * (p ^ s * (t / p ^ s % p)) := by
    have hmono : p * p ^ s ≤ (2 * (t / p ^ s % p)) * p ^ s := Nat.mul_le_mul_right _ hdigit
    calc p * p ^ s ≤ (2 * (t / p ^ s % p)) * p ^ s := hmono
      _ = 2 * (p ^ s * (t / p ^ s % p)) := by ring
  calc p ^ (s + 2) = p * p ^ (s + 1) := hpow2
    _ = p * (p * p ^ s) := by rw [hps]
    _ ≤ p * (2 * (p ^ s * (t / p ^ s % p))) := Nat.mul_le_mul_left _ hkey
    _ = 2 * (p * (p ^ s * (t / p ^ s % p))) := by ring
    _ ≤ 2 * (p * (t % p ^ (s + 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hXle)
    _ ≤ 2 * (i + p * (t % p ^ (s + 1))) := by
        apply Nat.mul_le_mul_left
        exact Nat.le_add_left _ _

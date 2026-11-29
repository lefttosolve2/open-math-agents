import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3

/-! If p^a | n + 1 then the lowest a base-p digits of n equal p - 1, giving at least a carries. -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3.H2 := by
  intro p a n hp hn hdiv
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
    have hpow_le : p ^ (a - 1) ≤ n := by
      have hle : p ^ a ≤ n + 1 := Nat.le_of_dvd (by omega) hdiv
      have hp2 := hp.two_le
      have hmul : p ^ (a - 1) * p = p ^ a := by
        conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      have h1 : 1 ≤ p ^ (a - 1) := Nat.one_le_pow _ _ hp.pos
      nlinarith
    have hlog : a - 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hpow_le
    have hsub : Ico 1 (a + 1) ⊆
        (Ico 1 (Nat.log p n + 2)).filter (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hj.1, by omega⟩, ?_⟩
      have hpj : p ^ j ∣ n + 1 := (pow_dvd_pow p (by omega : j ≤ a)).trans hdiv
      obtain ⟨q, hq⟩ := hpj
      have hqpos : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq
        omega
      have hpow_split : p ^ j = p ^ (j - 1) * p := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
      have hpos : 0 < p ^ (j - 1) := pow_pos hp.pos _
      have hn_eq : n = p ^ (j - 1) * (p * q - 1) + (p ^ (j - 1) - 1) := by
        have h1 : p ^ (j - 1) * (p * q) = p ^ (j - 1) * (p * q - 1) + p ^ (j - 1) := by
          have hpq : 1 ≤ p * q := Nat.mul_pos hp.pos hqpos
          conv_lhs => rw [show p * q = (p * q - 1) + 1 by omega, mul_add, mul_one]
        rw [hpow_split, mul_assoc] at hq
        omega
      have hdiv_eq : n / p ^ (j - 1) = p * q - 1 := by
        conv_lhs => rw [hn_eq]
        rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega : p ^ (j - 1) - 1 < p ^ (j - 1)),
          add_zero]
      have hmod_eq : (p * q - 1) % p = p - 1 := by
        have h2 : p * q - 1 = p * (q - 1) + (p - 1) := by
          have : p * q = p * (q - 1) + p := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega, mul_add, mul_one]
          have hp2 := hp.two_le
          omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := hp.two_le; omega)]
      rw [hdiv_eq, hmod_eq]
      have := hp.two_le
      omega
    calc a = (Ico 1 (a + 1)).card := by simp
      _ ≤ ((Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card :=
          Finset.card_le_card hsub

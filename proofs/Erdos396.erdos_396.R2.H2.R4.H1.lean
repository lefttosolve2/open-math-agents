import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R4.H1 := by
  refine ⟨fun n p j m hp hj h1 h2 => ?_, fun k n p hp hkp hkn hdvd h2 => ?_⟩
  · haveI : Fact p.Prime := ⟨hp⟩
    have hP1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
    have hPle : p ^ j ≤ (2 * m + 1) * p ^ j := Nat.le_mul_of_pos_left (p ^ j) (by omega)
    have hdm := Nat.div_add_mod n (p ^ j)
    have hr := Nat.mod_lt n (show p ^ j > 0 by omega)
    have hcarry : p ^ j ≤ 2 * (n % p ^ j) := by
      by_contra hc
      push_neg at hc
      have h3 : (2 * m + 1) * p ^ j < (2 * (n / p ^ j) + 1) * p ^ j := by
        calc (2 * m + 1) * p ^ j ≤ 2 * n := h1
          _ = 2 * (p ^ j * (n / p ^ j)) + 2 * (n % p ^ j) := by omega
          _ < 2 * (p ^ j * (n / p ^ j)) + p ^ j := by omega
          _ = (2 * (n / p ^ j) + 1) * p ^ j := by ring
      have h4 : 2 * m + 1 < 2 * (n / p ^ j) + 1 := Nat.lt_of_mul_lt_mul_right h3
      have h5 : (2 * m + 2) * p ^ j ≤ 2 * (p ^ j * (n / p ^ j)) := by
        calc (2 * m + 2) * p ^ j ≤ (2 * (n / p ^ j)) * p ^ j :=
              Nat.mul_le_mul_right _ (by omega)
          _ = 2 * (p ^ j * (n / p ^ j)) := by ring
      omega
    have hjlog : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt (by omega)
    have hv := padicValNat_choose (p := p) (n := 2 * n) (k := n)
      (b := Nat.log p (2 * n) + 1) (by omega) (by omega)
    have hmem : j ∈ (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun i => p ^ i ≤ n % p ^ i + (2 * n - n) % p ^ i) := by
      rw [Finset.mem_filter, Finset.mem_Ico, show 2 * n - n = n by omega]
      exact ⟨⟨hj, by omega⟩, by omega⟩
    have hcard : 1 ≤ padicValNat p ((2 * n).choose n) := by
      rw [hv]
      exact Finset.card_pos.mpr ⟨j, hmem⟩
    show p ∣ (2 * n).choose n
    exact dvd_of_one_le_padicValNat hcard
  · intro hcb
    haveI : Fact p.Prime := ⟨hp⟩
    have hmod := (OMA.R_Erdos396_erdos_396_R2_H2_R4.prime_dvd_descFactorial_iff_mod_le hp (by omega) hkn).mp hdvd
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      rw [Nat.centralBinom_zero, Nat.dvd_one] at hcb
      exact hp.ne_one hcb
    · have hv := padicValNat_choose (p := p) (n := 2 * n) (k := n) (b := 1 + 1) (by omega)
        (Nat.log_lt_of_lt_pow (by omega) h2)
      rw [Nat.Ico_succ_singleton, Finset.filter_singleton, show 2 * n - n = n by omega] at hv
      rw [if_neg (show ¬ (p ^ 1 ≤ n % p ^ 1 + n % p ^ 1) by simp only [pow_one]; omega)] at hv
      have h1 : 1 ≤ padicValNat p ((2 * n).choose n) :=
        one_le_padicValNat_of_dvd (Nat.choose_ne_zero (by omega)) hcb
      rw [hv] at h1
      simp at h1

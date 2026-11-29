import OMAReductions.R_Erdos396_erdos_396_R5

-- Step Erdos396.erdos_396.R5.H1
-- Credit: @heftystepon123-bit

open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5.H1 := by
  intro M T p R i hp hpM hip hiM
  let q := p ^ (R + 1)
  let B := (range q).filter fun c => c % p = i ∧ ∀ r ∈ range R, 2 * ((c / p ^ (r + 1)) % p) < p
  have hsub : ((range T).filter fun t =>
      p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom) ⊆
      B.biUnion fun c => (range T).filter fun t => M * (t + 1) ≡ c + 1 [MOD q] := by
    intro t ht
    obtain ⟨htT, hpd, hncb⟩ := mem_filter.mp ht
    set n := M * (t + 1) - 1
    have hMpos : 1 ≤ M := by omega
    have hn1 : n + 1 = M * (t + 1) := Nat.sub_add_cancel (by nlinarith)
    have hc_mem : n % q ∈ B := by
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n (pow_pos hp.pos _)), ?_, ?_⟩
      · rw [Nat.mod_mod_of_dvd n (dvd_pow_self p (Nat.succ_ne_zero R))]
        have hin : i ≤ n := by nlinarith
        obtain ⟨k, hk⟩ := hpd
        have : n = p * k + i := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hip]
      · intro r hr
        rw [mem_range] at hr
        have hdig : (n % q) / p ^ (r + 1) % p = n / p ^ (r + 1) % p := by
          have hpow : q = p ^ (r + 1) * p ^ (R - r) := by
            dsimp only [q]; rw [← pow_add, show r + 1 + (R - r) = R + 1 by omega]
          rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
        rw [hdig]
        by_contra hge
        have hmod : p ≤ 2 * (n / p ^ (r + 1) % p) := by omega
        have hcarry : p ^ (r + 2) ≤ 2 * (n % p ^ (r + 2)) := by
          have h2 : (n % p ^ (r + 2)) / p ^ (r + 1) = n / p ^ (r + 1) % p := by
            rw [pow_succ, Nat.mod_mul_right_div_self]
          have h3 := Nat.div_mul_le_self (n % p ^ (r + 2)) (p ^ (r + 1))
          rw [h2] at h3
          calc p ^ (r + 2) = p * p ^ (r + 1) := by rw [pow_succ, mul_comm]
            _ ≤ 2 * (n / p ^ (r + 1) % p) * p ^ (r + 1) := Nat.mul_le_mul_right _ hmod
            _ = 2 * ((n / p ^ (r + 1) % p) * p ^ (r + 1)) := by ring
            _ ≤ 2 * (n % p ^ (r + 2)) := Nat.mul_le_mul_left 2 h3
        have hlog := Nat.le_log_of_pow_le hp.one_lt
          (show p ^ (r + 2) ≤ n + n by have := Nat.mod_le n (p ^ (r + 2)); omega)
        have hpos : 0 < n.centralBinom.factorization p := by
          rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
            Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
          exact card_pos.mpr ⟨r + 2, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩⟩
        exact hpos.ne' (Nat.factorization_eq_zero_of_not_dvd hncb)
    refine mem_biUnion.mpr ⟨n % q, hc_mem, mem_filter.mpr ⟨htT, ?_⟩⟩
    rw [← hn1]
    exact Nat.ModEq.add_right 1 (Nat.mod_modEq n q).symm
  have hcop : q.Coprime M := (hp.coprime_iff_not_dvd.mpr hpM).pow_left (R + 1)
  calc _ ≤ (B.biUnion fun c => (range T).filter fun t => M * (t + 1) ≡ c + 1 [MOD q]).card := card_le_card hsub
    _ ≤ ∑ c ∈ B, ((range T).filter fun t => M * (t + 1) ≡ c + 1 [MOD q]).card := card_biUnion_le
    _ ≤ ∑ _c ∈ B, (T / q + 1) := sum_le_sum fun c _ => OMA.R_Erdos396_erdos_396_R5.congruence_count M T q (c + 1) hcop
    _ = (T / q + 1) * B.card := by simp [mul_comm]

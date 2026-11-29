import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R2.H2
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R2.H2 := by
  intro n p r hp h
  have hq : 0 < p ^ r := pow_pos hp.pos r
  have h1 : n = p ^ r * (n / p ^ r) + n % p ^ r := (Nat.div_add_mod n (p ^ r)).symm
  have h2 : n / p ^ r = p * ((n / p ^ r) / p) + (n / p ^ r) % p := (Nat.div_add_mod (n / p ^ r) p).symm
  have hlt : p ^ r * ((n / p ^ r) % p) + n % p ^ r < p ^ r * p := by
    have h3 : p ^ r * ((n / p ^ r) % p) ≤ p ^ r * (p - 1) :=
      Nat.mul_le_mul_left _ (by have := Nat.mod_lt (n / p ^ r) hp.pos; omega)
    have h4 : p ^ r * (p - 1) + p ^ r = p ^ r * p := by
      calc p ^ r * (p - 1) + p ^ r = p ^ r * ((p - 1) + 1) := by ring
        _ = p ^ r * p := by rw [Nat.sub_add_cancel hp.one_lt.le]
    exact (Nat.add_lt_add_of_le_of_lt h3 (Nat.mod_lt n hq)).trans_eq h4
  have hdecomp : n = (p ^ r * ((n / p ^ r) % p) + n % p ^ r) + (p ^ r * p) * ((n / p ^ r) / p) := by
    conv_lhs => rw [h1, h2]
    ring
  have hrem : n % p ^ (r + 1) = p ^ r * ((n / p ^ r) % p) + n % p ^ r := by
    rw [pow_succ]
    conv_lhs => rw [hdecomp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hcond : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    rw [hrem, pow_succ]
    calc p ^ r * p ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ h
      _ = 2 * (p ^ r * ((n / p ^ r) % p)) := by ring
      _ ≤ 2 * (p ^ r * ((n / p ^ r) % p) + n % p ^ r) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have h := hcond
  set j := r + 1 with hjdef
  have hj : 1 ≤ j := by omega
  have hpj2 : 2 ≤ p ^ j := by
    have h1 : p ^ 1 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
    rw [pow_one] at h1
    have hp2 := hp.two_le
    omega
  have hn1 : 1 ≤ n := by
    by_contra hc
    have h0 : n = 0 := by omega
    rw [h0, Nat.zero_mod] at h
    exact (Nat.not_le_of_gt (pow_pos hp.pos j) h).elim
  have hlog : j ≤ Nat.log p (2 * n) := by
    rw [Nat.le_log_iff_pow_le hp.one_lt (by omega)]
    have hm := Nat.mod_le n (p ^ j)
    omega
  have hmem : j ∈ (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun i => p ^ i ≤ 2 * (n % p ^ i)) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hj, hlog⟩, h⟩
  have hcard : 0 < ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card :=
    Finset.card_pos.mpr ⟨j, hmem⟩
  have hfac : (Nat.centralBinom n).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' (n := n) (k := n) (b := Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)
  have hsub : ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))) ⊆
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_Ico]
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    refine ⟨⟨h1, by omega⟩, ?_⟩
    rw [← two_mul]
    exact h3
  have hle : ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card ≤
      (Nat.centralBinom n).factorization p := by
    rw [hfac]
    exact Finset.card_le_card hsub
  have hpos : 0 < (Nat.centralBinom n).factorization p := by omega
  exact Nat.dvd_of_factorization_pos (by omega)


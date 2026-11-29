import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R3.H1
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3.H1 := by
  intro n p j hp hj hlt
  have hcond : p ^ j ≤ 2 * (n % p ^ j) := by
    have hpj : 0 < p ^ j := pow_pos hp.pos j
    set q := n / p ^ j with hq
    set r := n % p ^ j with hr
    have hn : n = p ^ j * q + r := by rw [hq, hr]; exact (Nat.div_add_mod n (p ^ j)).symm
    have h2n : 2 * n = p ^ j * (2 * q) + 2 * r := by rw [hn]; ring
    have hdiv : (2 * n) / p ^ j = 2 * q + (2 * r) / p ^ j := by
      rw [h2n, add_comm, Nat.add_mul_div_left (2 * r) (2 * q) hpj]; ring
    rw [hdiv, hq] at hlt
    rw [← Nat.add_zero (2 * q)] at hlt
    have h1 : 0 < (2 * r) / p ^ j := Nat.add_lt_add_iff_left.mp hlt
    have h2 : 1 ≤ (2 * r) / p ^ j := h1
    have h3 := (Nat.le_div_iff_mul_le hpj).mp h2
    rw [one_mul] at h3
    rw [hr]
    exact h3
  have h := hcond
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


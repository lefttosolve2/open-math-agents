import OMAReductions.R_Erdos396_erdos_396_R35

private lemma r35_desc_eq_prod (n k : ℕ) (hkn : k < n) :
    n.descFactorial (k + 1) = ∏ m ∈ Finset.Icc (n - k) n, m := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hk' : k < n := by omega
    rw [Nat.descFactorial_succ, ih n hk']
    have hsplit : Finset.Icc (n - (k + 1)) n = insert (n - (k + 1)) (Finset.Icc (n - k) n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n - (k + 1) ∉ Finset.Icc (n - k) n := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.prod_insert hnotmem]

private lemma r35_desc_ne_zero (n k : ℕ) (hkn : k < n) : n.descFactorial (k + 1) ≠ 0 := by
  rw [r35_desc_eq_prod n k hkn]
  exact Finset.prod_ne_zero_iff.mpr fun m hm => by
    have := (Finset.mem_Icc.mp hm).1; omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R35.H1 := by
  intro k n hkn
  have hid : ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) =
      n.centralBinom * (n.descFactorial (k + 1)) := by
    have h1 : ((2 * n).choose (n + k + 1)) * ((n + k + 1).factorial * (n - (k + 1)).factorial) =
        (2 * n).factorial := by
      have hsub : 2 * n - (n + k + 1) = n - (k + 1) := by omega
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : n + k + 1 ≤ 2 * n)
      rw [hsub] at h
      simpa [mul_assoc] using h
    have h2 : n.centralBinom * (n.factorial * n.factorial) = (2 * n).factorial := by
      simpa [Nat.centralBinom, mul_assoc, two_mul] using
        Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    have hf1 : (n + k + 1).factorial = ((n + k + 1).descFactorial (k + 1)) * n.factorial := by
      have h := Nat.factorial_mul_descFactorial (n := n + k + 1) (k := k + 1) (by omega)
      have heq : n + k + 1 - (k + 1) = n := by omega
      rw [heq, mul_comm] at h
      exact h.symm
    have hf2 : n.factorial = (n.descFactorial (k + 1)) * (n - (k + 1)).factorial := by
      have h := Nat.factorial_mul_descFactorial (n := n) (k := k + 1) (by omega)
      rw [mul_comm] at h
      exact h.symm
    have hmul : (((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1))) *
        (n.factorial * (n - (k + 1)).factorial) =
        (n.centralBinom * (n.descFactorial (k + 1))) *
        (n.factorial * (n - (k + 1)).factorial) := by
      calc (((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1))) *
            (n.factorial * (n - (k + 1)).factorial)
          = ((2 * n).choose (n + k + 1)) *
            (((n + k + 1).descFactorial (k + 1) * n.factorial) * (n - (k + 1)).factorial) := by ring
        _ = ((2 * n).choose (n + k + 1)) * ((n + k + 1).factorial * (n - (k + 1)).factorial) := by rw [← hf1]
        _ = (2 * n).factorial := h1
        _ = n.centralBinom * (n.factorial * n.factorial) := h2.symm
        _ = n.centralBinom * (((n.descFactorial (k + 1)) * (n - (k + 1)).factorial) * n.factorial) := by
            conv_lhs => arg 2; arg 1; rw [hf2]
        _ = (n.centralBinom * (n.descFactorial (k + 1))) * (n.factorial * (n - (k + 1)).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right
      (mul_pos (Nat.factorial_pos n) (Nat.factorial_pos (n - (k + 1)))) hmul
  have hsq : n.descFactorial (k + 1) ∣ n.centralBinom ↔
      (n.descFactorial (k + 1)) ^ 2 ∣
        ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) := by
    rw [hid, sq]
    exact (Nat.mul_dvd_mul_iff_right (Nat.pos_of_ne_zero (r35_desc_ne_zero n k hkn))).symm
  refine ⟨hid, hsq, ?_⟩
  intro p hp h2k hpdvd
  have hnot_adj : ¬ p ∣ (n + k + 1).descFactorial (k + 1) := by
    intro hadj
    rw [r35_desc_eq_prod n k hkn, hp.prime.dvd_finset_prod_iff] at hpdvd
    rw [r35_desc_eq_prod (n + k + 1) k (by omega), hp.prime.dvd_finset_prod_iff] at hadj
    obtain ⟨m₁, hm₁, hpm₁⟩ := hpdvd
    obtain ⟨m₂, hm₂, hpm₂⟩ := hadj
    obtain ⟨h1lo, h1hi⟩ := Finset.mem_Icc.mp hm₁
    obtain ⟨h2lo, h2hi⟩ := Finset.mem_Icc.mp hm₂
    have hdiff : p ∣ m₂ - m₁ := Nat.dvd_sub hpm₂ hpm₁
    have hle := Nat.le_of_dvd (by omega) hdiff
    omega
  refine ⟨hnot_adj, fun hdvd => ?_⟩
  have hsq_dvd : (n.descFactorial (k + 1)) ^ 2 ∣
      ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) := hsq.mp hdvd
  have hp2_dvd : p ^ 2 ∣ ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) :=
    (pow_dvd_pow_of_dvd hpdvd 2).trans hsq_dvd
  have hcop : Nat.Coprime (p ^ 2) ((n + k + 1).descFactorial (k + 1)) :=
    (hp.coprime_iff_not_dvd.mpr hnot_adj).pow_left 2
  exact hcop.dvd_of_dvd_mul_right hp2_dvd

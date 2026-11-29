import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1
-- Credit: @ChristFollower873461
-- H1 := ∀ n p : ℕ, 9 ≤ n → p.Prime → 17 < p → 2*n < p^3 →   (p ∣ n.descFactorial 9 → p^2 ≤ 2*(n % p^2)) →   (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  intro n p hn hp hbig _ hcarry
  by_cases hd : p ∣ n.descFactorial 9
  · have hc := hcarry hd
    have rem {i m : ℕ} (hi : i < 9) (him : i < m) (h : m ∣ n-i) : n % m = i := by
      obtain ⟨k,hk⟩ := h
      rw [show n = i+m*k by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt him]
    obtain ⟨i,hi,hdi⟩ := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2.prime_has_offset hp hd
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply
      (fun j hj => by have := Finset.mem_range.mp hj; omega : ∀ j ∈ Finset.range 9, n-j ≠ 0),
      Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi) (by
        intro j hj hne
        apply Nat.factorization_eq_zero_of_not_dvd
        intro h
        have hji := Finset.mem_range.mp hj
        exact hne ((rem hji (by omega) h).symm.trans (rem hi (by omega) hdi)))]
    have h1 : (n-i).factorization p ≤ 1 := by
      by_contra! hh
      have hl : 17 < p^2 := by nlinarith
      have hd2 : p^2 ∣ n-i := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hh
      rw [rem (m := p^2) hi (by omega) hd2] at hc
      omega
    apply h1.trans
    rw [Nat.centralBinom,two_mul,Nat.factorization_choose' hp (show Nat.log p (n+n) < Nat.log p (n+n)+3 by omega)]
    exact Finset.card_pos.mpr ⟨2,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by decide,by omega⟩,by simpa [two_mul] using hc⟩⟩
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _


import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1

open Finset

theorem fact_sol (p e n i : ℕ) (hp : p.Prime) (h : p ^ e ∣ n + 1) (hi : i < n)
    (hlt : (i + 1).factorization p < e) :
    (n - i).factorization p = (i + 1).factorization p := by
  have hni : n - i ≠ 0 := by omega
  have heq : n + 1 = (n - i) + (i + 1) := by omega
  apply le_antisymm
  · by_contra hc
    have h1 : p ^ ((i + 1).factorization p + 1) ∣ n - i :=
      (hp.pow_dvd_iff_le_factorization hni).2 (by omega)
    have h2 : p ^ ((i + 1).factorization p + 1) ∣ n + 1 := (pow_dvd_pow p (by omega)).trans h
    rw [heq] at h2
    exact Nat.pow_succ_factorization_not_dvd (by omega : i + 1 ≠ 0) hp ((Nat.dvd_add_right h1).1 h2)
  · apply (hp.pow_dvd_iff_le_factorization hni).1
    have h2 : p ^ ((i + 1).factorization p) ∣ n + 1 := (pow_dvd_pow p (by omega)).trans h
    rw [heq] at h2
    exact (Nat.dvd_add_left (Nat.ordProj_dvd (i + 1) p)).1 h2

theorem carry_sol (p e n : ℕ) (hp : p.Prime) (h : p ^ e ∣ n + 1) :
    e ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  have hsub : Finset.Ico 1 (e + 1) ⊆ (Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hd : p ^ j ∣ n + 1 := (pow_dvd_pow p (by omega)).trans h
    have h2 : 2 ≤ p ^ j := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hd
    have hjl : j < p ^ j := Nat.lt_pow_self hp.one_lt
    have hmod : n % p ^ j = p ^ j - 1 := by
      obtain ⟨c, hc⟩ := hd
      cases c with
      | zero => simp at hc
      | succ c =>
        have hn : n = (p ^ j - 1) + p ^ j * c := by
          rw [Nat.mul_succ] at hc
          omega
        conv_lhs => rw [hn]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [Finset.mem_filter, Finset.mem_Ico, hmod]
    omega
  have := Finset.card_le_card hsub
  simpa using this

theorem sumfac_sol (p k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p = (k + 1).factorial.factorization p := by
  rw [← Finset.prod_range_add_one_eq_factorial, Nat.factorization_prod_apply]
  intro i _
  omega

theorem desc_sol (p k n : ℕ) (hk : k < n) :
    (Nat.descFactorial n (k + 1)).factorization p =
      ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply]
  intro i hi
  rw [Finset.mem_range] at hi
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1.H1 := by
  intro p k n hp hpk hkn hdiv
  have h2p := hp.two_le
  have hf : 1 ≤ (2 * k).factorial.factorization p :=
    (hp.dvd_iff_one_le_factorization (Nat.factorial_ne_zero _)).1 (hp.dvd_factorial.2 hpk)
  have he : p ^ (2 * (2 * k).factorial.factorization p) ∣ n + 1 := by
    refine dvd_trans ?_ hdiv
    rw [two_mul ((2 * k).factorial.factorization p), pow_add, sq]
    exact mul_dvd_mul (Nat.ordProj_dvd _ p) (Nat.ordProj_dvd _ p)
  have htop : (k + 1).factorial.factorization p ≤ (2 * k).factorial.factorization p :=
    (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).2
      (Nat.factorial_dvd_factorial (by omega)) p
  have hv : ∀ i ∈ Finset.range (k + 1), padicValNat p (n - i) = (i + 1).factorization p := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← Nat.factorization_def _ hp]
    refine fact_sol p _ n i hp he (by omega) ?_
    have : (i + 1).factorization p ≤ (k + 1).factorial.factorization p :=
      (Nat.factorization_le_iff_dvd (by omega) (Nat.factorial_ne_zero _)).2
        (Nat.dvd_factorial (by omega) (by omega)) p
    omega
  rw [Finset.sum_congr rfl hv, sumfac_sol]
  exact le_trans (by omega) (carry_sol p _ n hp he)

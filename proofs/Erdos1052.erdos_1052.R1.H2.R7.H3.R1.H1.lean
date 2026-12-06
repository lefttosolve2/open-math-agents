import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R7_H3_R1

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R7.H3.R1.H1`:
for every `a ≥ 4`, `2 ^ a + 1` has a prime divisor `r > 3`.
-/

private lemma three_pow_four_mul_mod16 (q : ℕ) : 3 ^ (4 * q) % 16 = 1 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have h : 3 ^ (4 * (q + 1)) = 3 ^ (4 * q) * 81 := by ring
    rw [h, Nat.mul_mod, ih]

private lemma three_pow_four_mul_mod5 (q : ℕ) : 3 ^ (4 * q) % 5 = 1 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have h : 3 ^ (4 * (q + 1)) = 3 ^ (4 * q) * 81 := by ring
    rw [h, Nat.mul_mod, ih]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R7_H3_R1.H1 := by
  intro a ha
  by_contra hno
  push Not at hno
  set n := 2 ^ a + 1
  have hn_ne : n ≠ 0 := by positivity
  have h2_not_dvd : ¬ 2 ∣ n := by
    have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    intro h
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp h
    omega
  have hsub : n.primeFactors ⊆ {3} := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hple : p ≤ 3 := by
      by_contra hgt
      exact hno p hpp (by omega) hpd
    have hp2 : 2 ≤ p := hpp.two_le
    have hne2 : p ≠ 2 := fun h => h2_not_dvd (h ▸ hpd)
    exact Finset.mem_singleton.mpr (by omega)
  have hn_eq : n = 3 ^ n.factorization 3 := by
    have hprod := Nat.prod_primeFactors_pow_factorization hn_ne
    have hsub_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p =
        ∏ p ∈ ({3} : Finset ℕ), p ^ n.factorization p := by
      refine Finset.prod_subset hsub ?_
      intro p _ hpnot
      have h0 : n.factorization p = 0 := by
        rw [Nat.mem_primeFactors] at hpnot
        by_contra hne
        apply hpnot
        have hpp : p.Prime := by
          by_contra hnp
          exact hne (Nat.factorization_eq_zero_of_not_prime n hnp)
        exact ⟨hpp, (hpp.dvd_iff_one_le_factorization hn_ne).mpr (by omega), hn_ne⟩
      simp [h0]
    exact hprod.trans (hsub_prod.trans (Finset.prod_singleton _ 3))
  set k := n.factorization 3
  have h16_dvd : 16 ∣ 2 ^ a := by
    have h4 : 2 ^ 4 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha
    simpa using h4
  have hmod16 : 3 ^ k % 16 = 1 := by
    rw [← hn_eq]
    obtain ⟨m, hm⟩ := h16_dvd
    have : n = 16 * m + 1 := by omega
    rw [this]
    omega
  have hk4 : 4 ∣ k := by
    have hdiv : k = 4 * (k / 4) + k % 4 := by omega
    have hrem : 3 ^ k % 16 = 3 ^ (k % 4) % 16 := by
      conv_lhs => rw [hdiv]
      rw [pow_add, Nat.mul_mod, three_pow_four_mul_mod16, one_mul, Nat.mod_mod]
    rw [hrem] at hmod16
    have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
    have hzero : k % 4 = 0 := by
      generalize k % 4 = r at hlt hmod16
      interval_cases r <;> first | rfl | norm_num at hmod16
    exact Nat.dvd_of_mod_eq_zero hzero
  obtain ⟨q, hq⟩ := hk4
  have hmod5 : 3 ^ k % 5 = 1 := by
    rw [hq]
    exact three_pow_four_mul_mod5 q
  have h5_dvd : 5 ∣ 2 ^ a := by
    have h2a : 2 ^ a + 1 = 3 ^ k := hn_eq
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have h5_dvd_2 : 5 ∣ 2 := (by decide : Nat.Prime 5).dvd_of_dvd_pow h5_dvd
  omega

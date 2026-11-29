import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H3_R1_H2_R1

-- Proof of Erdos1052.erdos_1052.R6.H2.R3.H2.R2.H3.R1.H2.R1.H1
-- Credit: @TheBarLab

/-!
# Proof of Catalan `(2, 3)` Prime Supplier `r > 3` Dividing `2 ^ a + 1` (`a ≥ 4`)

We prove `OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H3_R1_H2_R1.H1`: if `2 ^ a + 1` had no prime
divisor `r > 3`, then `2 ^ a + 1 = 3 ^ k`; reducing mod `8` forces `k = 2 * m`, so
`2 ^ a = (3 ^ m - 1) * (3 ^ m + 1)`, forcing `3 ^ m - 1 = 2`, `3 ^ m + 1 = 4`, and `a = 3 < 4`.
-/

namespace OMA.R_Erdos1052_R6_H2_R3_H2_R2_H3_R1_H2_R1_H1Helper

lemma three_pow_even_mod_eight (m : ℕ) : 3 ^ (2 * m) % 8 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 3 ^ (2 * (m + 1)) = 3 ^ (2 * m) * 9 := by ring
    rw [h1, Nat.mul_mod, ih]

theorem exists_prime_gt_three_dvd_two_pow_add_one :
    ∀ a : ℕ, 4 ≤ a → ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ 2 ^ a + 1 := by
  intro a ha
  by_contra hno
  push Not at hno
  have hne0 : 2 ^ a + 1 ≠ 0 := by positivity
  have hpf_sub : (2 ^ a + 1).primeFactors ⊆ {3} := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqdvd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h2dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2dvd).mp hqdvd
      omega
    have hqle : q ≤ 3 := by
      by_contra hgt
      exact hno q hqp (by omega) hqdvd
    have hqge2 := hqp.two_le
    exact Finset.mem_singleton.mpr (by omega)
  have h16 : 16 ≤ 2 ^ a := by
    have h := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
    norm_num at h
    exact h
  have hpow3 : 2 ^ a + 1 = 3 ^ ((2 ^ a + 1).factorization 3) := by
    have hprod := Nat.prod_factorization_pow_eq_self hne0
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    by_cases h3 : 3 ∈ (2 ^ a + 1).primeFactors
    · have hpeq : (2 ^ a + 1).primeFactors = {3} :=
        Finset.Subset.antisymm hpf_sub (Finset.singleton_subset_iff.mpr h3)
      rw [hpeq, Finset.prod_singleton] at hprod
      exact hprod.symm
    · have hpeq : (2 ^ a + 1).primeFactors = ∅ := by
        ext q
        simp only [Finset.notMem_empty, iff_false]
        intro hq
        have := Finset.mem_singleton.mp (hpf_sub hq)
        subst this
        exact h3 hq
      rw [hpeq, Finset.prod_empty] at hprod
      omega
  set k := (2 ^ a + 1).factorization 3
  have h8dvd : 8 ∣ 2 ^ a := by
    have : 2 ^ 3 ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  have hmod8 : (2 ^ a + 1) % 8 = 1 := by omega
  have hkeven : Even k := by
    rcases Nat.even_or_odd k with hev | ⟨m, hm⟩
    · exact hev
    · have h3m : 3 ^ (2 * m + 1) % 8 = 3 := by
        rw [pow_succ, Nat.mul_mod, three_pow_even_mod_eight]
      rw [hpow3, hm, h3m] at hmod8
      omega
  obtain ⟨m, hm⟩ := hkeven
  rw [hm] at hpow3
  have h3m_ge1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  have hfact : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ a := by
    have hsq : 3 ^ (m + m) = (3 ^ m) ^ 2 := by rw [pow_add, sq]
    have hz : (((3 ^ m - 1) * (3 ^ m + 1) + 1 : ℕ) : ℤ) = (((3 ^ m) ^ 2 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h3m_ge1]
      ring
    have hnat : (3 ^ m - 1) * (3 ^ m + 1) + 1 = (3 ^ m) ^ 2 := by exact_mod_cast hz
    omega
  have hd1 : 3 ^ m - 1 ∣ 2 ^ a := ⟨3 ^ m + 1, hfact.symm⟩
  have hd2 : 3 ^ m + 1 ∣ 2 ^ a := ⟨3 ^ m - 1, by rw [mul_comm]; exact hfact.symm⟩
  obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd1
  obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2
  have hdiff : 2 ^ u + 2 = 2 ^ v := by omega
  have hu1 : u = 1 := by
    by_cases hu0 : u = 0
    · rw [hu0] at hdiff
      have hv_ge : 1 ≤ v := by
        by_contra hv0
        have : v = 0 := by omega
        rw [this] at hdiff
        omega
      have h2v : 2 ∣ 2 ^ v := dvd_pow_self 2 (by omega)
      omega
    · by_cases hu2 : 2 ≤ u
      · have h4u : 4 ∣ 2 ^ u := by
          have : 2 ^ 2 ∣ 2 ^ u := Nat.pow_dvd_pow 2 hu2
          simpa using this
        have huv : u < v := by
          by_contra hle
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (not_lt.mp hle)
          omega
        have h4v : 4 ∣ 2 ^ v := by
          have : 2 ^ 2 ∣ 2 ^ v := Nat.pow_dvd_pow 2 (by omega)
          simpa using this
        omega
      · omega
  rw [hu1] at hdiff
  have hv4 : 2 ^ v = 4 := by omega
  rw [hu, hv, hu1, hv4] at hfact
  omega

end OMA.R_Erdos1052_R6_H2_R3_H2_R2_H3_R1_H2_R1_H1Helper

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H3_R1_H2_R1.H1 :=
  OMA.R_Erdos1052_R6_H2_R3_H2_R2_H3_R1_H2_R1_H1Helper.exists_prime_gt_three_dvd_two_pow_add_one

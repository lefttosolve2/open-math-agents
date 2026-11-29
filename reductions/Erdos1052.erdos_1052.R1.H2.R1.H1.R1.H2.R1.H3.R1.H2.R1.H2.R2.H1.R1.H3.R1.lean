import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R2.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R2.H1.R1.H3
-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1_H3_R1

/-- Doubling links with a successor of the form 2^u * 5^w. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
      21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n →
    padicValNat 2 n % 52 ≠ 26 →
    ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, 5 < p →
      q + 1 = 2 * p → ∀ u w : ℕ, p + 1 = 2 ^ u * 5 ^ w → p ≤ B

/-- Quadrupling links with a successor of the form 3 * 2^u. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
      21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n →
    padicValNat 2 n % 52 ≠ 26 →
    ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, 5 < p →
      q + 1 = 4 * p → ∀ u : ℕ, p + 1 = 3 * 2 ^ u → p ≤ B

/-- Links whose even cofactor is at least six. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
      21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n →
    padicValNat 2 n % 52 ≠ 26 →
    ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, 5 < p →
      ∀ k u v w : ℕ, 3 ≤ k → q + 1 = 2 * p * k →
        v ≤ 1 → p + 1 = 2 ^ u * 3 ^ v * 5 ^ w → p ≤ B

private theorem small_prime_not_dvd {p r : ℕ}
    (hp : p.Prime) (hp5 : 5 < p) (hr : r.Prime) (hr5 : r ≤ 5) : ¬ r ∣ p := by
  intro hd
  have heq := (Nat.prime_dvd_prime_iff_eq hr hp).mp hd
  omega

private theorem no_three_in_double_link {p q : ℕ}
    (hq : q.Prime) (hp5 : 5 < p) (hedge : q + 1 = 2 * p) : ¬ 3 ∣ p + 1 := by
  rintro ⟨d, hd⟩
  exact small_prime_not_dvd hq (by omega) Nat.prime_three (by decide)
    ⟨2 * d - 1, by omega⟩

private theorem no_five_in_quadruple_link {p q : ℕ}
    (hq : q.Prime) (hp5 : 5 < p) (hedge : q + 1 = 4 * p) : ¬ 5 ∣ p + 1 := by
  rintro ⟨d, hd⟩
  exact small_prime_not_dvd hq (by omega) Nat.prime_five (by decide)
    ⟨4 * d - 1, by omega⟩

private theorem three_in_quadruple_link {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5 < p) (hedge : q + 1 = 4 * p) :
    3 ∣ p + 1 := by
  have hp3 : p % 3 ≠ 0 := fun h =>
    small_prime_not_dvd hp hp5 Nat.prime_three (by decide) (Nat.dvd_of_mod_eq_zero h)
  have hq3 : q % 3 ≠ 0 := fun h =>
    small_prime_not_dvd hq (by omega) Nat.prime_three (by decide) (Nat.dvd_of_mod_eq_zero h)
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn sole high evenFive small oddTwo mod14 bits residues mod8 d313 d157 d79 mod52
  specialize hA n hn sole high evenFive small oddTwo mod14 bits residues mod8 d313 d157 d79 mod52
  specialize hB n hn sole high evenFive small oddTwo mod14 bits residues mod8 d313 d157 d79 mod52
  specialize hC n hn sole high evenFive small oddTwo mod14 bits residues mod8 d313 d157 d79 mod52
  intro p hp q hq hp5 hsize hd u v w hv hshape
  have pp := Nat.prime_of_mem_primeFactors hp
  have qp := Nat.prime_of_mem_primeFactors hq
  have hodd := qp.eq_two_or_odd.resolve_left (by omega)
  have hcop := (Nat.coprime_primes Nat.prime_two pp).mpr (show 2 ≠ p by omega)
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd (show 2 ∣ q + 1 by omega) hd
  have hk0 : k ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hk
    omega
  by_cases hk1 : k = 1
  · have hedge : q + 1 = 2 * p := by simpa [hk1] using hk
    have hv0 : v = 0 := by
      by_contra hv0
      have hv1 : v = 1 := by omega
      apply no_three_in_double_link qp hp5 hedge
      refine ⟨2 ^ u * 5 ^ w, ?_⟩
      rw [hshape, hv1, pow_one]
      ac_rfl
    exact (hA p hp q hq hp5 hedge u w (by simpa [hv0] using hshape)).trans (le_max_left _ _)
  by_cases hk2 : k = 2
  · have hedge : q + 1 = 4 * p := by
      rw [hk, hk2]
      omega
    have hw0 : w = 0 := by
      by_contra hw0
      obtain ⟨d, hd⟩ := dvd_pow_self (5 : ℕ) hw0
      apply no_five_in_quadruple_link qp hp5 hedge
      refine ⟨2 ^ u * 3 ^ v * d, ?_⟩
      rw [hshape, hd]
      ac_rfl
    have hthree := three_in_quadruple_link pp qp hp5 hedge
    have hv1 : v = 1 := by
      by_contra hv1
      have hv0 : v = 0 := by omega
      have hd : 3 ∣ 2 ^ u := by simpa [hshape, hv0, hw0] using hthree
      exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
    have hform : p + 1 = 3 * 2 ^ u := by simpa [hv1, hw0, Nat.mul_comm] using hshape
    exact (hB p hp q hq hp5 hedge u hform).trans
      ((le_max_left B C).trans (le_max_right A (max B C)))
  exact (hC p hp q hq hp5 k u v w (by omega) hk hv hshape).trans
    ((le_max_right B C).trans (le_max_right A (max B C)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1_H3_R1

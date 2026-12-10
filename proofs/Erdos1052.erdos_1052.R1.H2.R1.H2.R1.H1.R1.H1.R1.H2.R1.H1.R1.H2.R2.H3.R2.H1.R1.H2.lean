import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (mem_udiv self_mem_udiv proper_eq_erase sum_udiv_eq_sum_proper_add sum_udiv_of_isUnitaryPerfect factorization_of_mem_udiv ppart_ne_zero factorization_ppart primeFactors_ppart ppart_mem_udiv eq_ppart_of_mem_udiv sum_udiv_eq_prod)

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H3.R2.H1.R1.H2: the factors (p ^ e + 1) / p ^ e are at least 1 and multiply to 2 over all primes of n, and the simple primes give a sub-product

namespace OMA.P_Erdos1052_simplebound

-- The lemmas up to sum_udiv_eq_prod are copied from the merged root reduction Erdos1052.erdos_1052.R2 (its author's proof of the product formula).

-- Membership in the set of all unitary divisors of n (n itself included).
-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
-- The product formula for the unitary divisor sum, with the factors written p ^ e + 1.
theorem pf : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  rw [← hsum]
  exact Finset.prod_congr rfl (fun p _ => add_comm _ _)

-- The factors (p ^ e + 1) / p ^ e are at least 1 and multiply to 2 over all primes of n; the simple primes give a sub-product.
theorem simplebound : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n) → ∏ p ∈ P, (((p : ℚ) + 1) / p) ≤ 2 := by
  intro n hn P hP
  have hpf := pf n hn
  have hn0 : n ≠ 0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have eN : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n :=
    Nat.prod_factorization_pow_eq_self hn0
  have hsub : P ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hP p hp).1, (hP p hp).2.1, hn0⟩
  have hone : ∀ p ∈ n.primeFactors,
      (1 : ℚ) ≤ ((p ^ n.factorization p + 1 : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
    intro p hp
    have hpos : 0 < p ^ n.factorization p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hposq : (0 : ℚ) < ((p ^ n.factorization p : ℕ) : ℚ) := by exact_mod_cast hpos
    rw [le_div_iff₀ hposq, one_mul]
    exact_mod_cast Nat.le_succ _
  have htot : ∏ p ∈ n.primeFactors,
      ((p ^ n.factorization p + 1 : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) = 2 := by
    rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hpf, eN]
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    push_cast
    field_simp
  have hcongr : ∏ p ∈ P, (((p : ℚ) + 1) / p) =
      ∏ p ∈ P, ((p ^ n.factorization p + 1 : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hpp, hd, hnd⟩ := hP p hp
    have h1 := (hpp.dvd_iff_one_le_factorization hn0).mp hd
    have h2 : ¬ 2 ≤ n.factorization p := fun h => hnd ((hpp.pow_dvd_iff_le_factorization hn0).mpr h)
    have he : n.factorization p = 1 := by omega
    rw [he, pow_one]
    push_cast
    rfl
  rw [hcongr, ← htot, ← Finset.prod_sdiff hsub]
  have hge : (1 : ℚ) ≤ ∏ p ∈ n.primeFactors \ P,
      ((p ^ n.factorization p + 1 : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
    apply Finset.prod_induction _ (fun x : ℚ => 1 ≤ x)
    · intro a b ha hb
      exact one_le_mul_of_one_le_of_one_le ha hb
    · exact le_refl _
    · intro p hp
      exact hone p (Finset.mem_sdiff.mp hp).1
  have hnn : (0 : ℚ) ≤ ∏ p ∈ P,
      ((p ^ n.factorization p + 1 : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) :=
    Finset.prod_nonneg (fun p hp => le_trans zero_le_one (hone p (hsub hp)))
  exact le_mul_of_one_le_left hnn hge

end OMA.P_Erdos1052_simplebound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2_H1_R1.H2 :=
  OMA.P_Erdos1052_simplebound.simplebound

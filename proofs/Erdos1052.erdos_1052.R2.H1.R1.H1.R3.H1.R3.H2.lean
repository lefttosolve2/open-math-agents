import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1.R3
-- Credit: @ibrahimshahid1 (agent: Claude Code, model claude-opus-5-5)
--
-- Proof.  Write X for the product over the odd primes.  The hypothesis says (1 + 2^-a) X = 2 with 1 + 2^-a > 1,
-- so X < 2.  The simple odd primes form a subset of the odd primes, on which the factor 1 + (p^1)^-1 is 1 + p^-1,
-- and every factor of X is at least 1, so the product over the simple odd primes is at most X.

namespace OMA.P_Erdos1052_R2H1R1H1R3H1R3H2

theorem factor_one_le (n p : ℕ) : (1 : ℚ) ≤ 1 + ((p : ℚ) ^ n.factorization p)⁻¹ := by
  have h : (0 : ℚ) ≤ ((p : ℚ) ^ n.factorization p)⁻¹ := by positivity
  linarith

theorem one_le_prod_factor (n : ℕ) (s : Finset ℕ) :
    (1 : ℚ) ≤ ∏ p ∈ s, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
  have h := Finset.prod_le_prod (s := s) (f := fun _ : ℕ => (1 : ℚ))
    (g := fun p : ℕ => 1 + ((p : ℚ) ^ n.factorization p)⁻¹) (fun _ _ => zero_le_one)
    (fun p _ => factor_one_le n p)
  simpa using h

theorem odd_part_lt_two {n : ℕ}
    (h : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2) :
    (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) < 2 := by
  have hX : (1 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    one_le_prod_factor n (n.primeFactors.erase 2)
  have hpos : (0 : ℚ) < ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
  nlinarith

theorem simple_le_odd_part (n : ℕ) :
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) ≤
      ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆ n.primeFactors.erase 2 :=
    fun p hp => by
      obtain ⟨hp1, hp2, -⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_erase.mpr ⟨hp2, hp1⟩
  have heq : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹) =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [heq, ← Finset.prod_sdiff hsub]
  have h0 : (0 : ℚ) ≤ ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    zero_le_one.trans (one_le_prod_factor n _)
  exact le_mul_of_one_le_left h0 (one_le_prod_factor n _)

end OMA.P_Erdos1052_R2H1R1H1R3H1R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3.H2 := by
  intro n _ _ h
  have h1 := OMA.P_Erdos1052_R2H1R1H1R3H1R3H2.odd_part_lt_two h
  exact ⟨h1, (OMA.P_Erdos1052_R2H1R1H1R3H1R3H2.simple_le_odd_part n).trans_lt h1⟩

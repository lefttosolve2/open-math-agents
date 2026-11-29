import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R1
-- Credit: @sarrazola

namespace OMA.S1052H2

/-- Split a product over the prime factors into the prime 2, the repeated odd primes and the
simple odd primes. -/
lemma split_prod {n : ℕ} (h2 : 2 ∈ n.primeFactors) (f : ℕ → ℕ) :
    ∏ p ∈ n.primeFactors, f p =
      f 2 * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), f q) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p) := by
  rw [← Finset.mul_prod_erase _ _ h2, mul_assoc]
  congr 1
  rw [← Finset.filter_ne', ← Finset.prod_filter_mul_prod_filter_not
    (n.primeFactors.filter (fun p => p ≠ 2)) (fun p => n.factorization p = 1), mul_comm,
    Finset.filter_filter, Finset.filter_filter]

end OMA.S1052H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1.H2 := by
  intro n hn ha h3
  dsimp only
  have hn0 : n ≠ 0 := hn.2.ne'
  have hv : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have ha1 : 1 ≤ padicValNat 2 n := ha.pos
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (hv ▸ ha1), hn0⟩
  refine ⟨ha1, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩, ?_, ?_⟩
  · have e1 := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have e2 := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
    rw [OMA.S1052H2.split_prod h2] at e1 e2
    have hS1 : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    have hS2 : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        p ^ n.factorization p =
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hS1] at e1
    rw [hS2] at e2
    rw [hv]
    calc _ = 2 * n := e1
      _ = 2 * ((2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.filter
            (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) *
            ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by
            rw [e2]
      _ = _ := by rw [pow_succ]; ring
  · have hc := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := n.primeFactors.filter (fun p => p ≠ 2)) (fun p => n.factorization p = 1)
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    simp only [ne_eq] at hsplit hc ⊢
    omega

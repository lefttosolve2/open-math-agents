import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1_H1_R1

/-- Bound the number of distinct exponents in a unitary perfect factorization. -/
def H1 : Prop :=
  ∃ d : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.image (fun p => n.factorization p)).card ≤ d

/-- Bound the number of prime divisors occurring with any one exponent. -/
def H2 : Prop :=
  ∃ m : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    ∀ e : ℕ, (n.primeFactors.filter (fun p => n.factorization p = e)).card ≤ m

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1.H1 := by
  rintro ⟨d, hd⟩ ⟨m, hm⟩
  refine ⟨d * m, ?_⟩
  intro n hn hprod
  let exponents := n.primeFactors.image (fun p => n.factorization p)
  calc
    n.primeFactors.card = ∑ e ∈ exponents,
        (n.primeFactors.filter (fun p => n.factorization p = e)).card :=
      Finset.card_eq_sum_card_image (fun p => n.factorization p) n.primeFactors
    _ ≤ ∑ _e ∈ exponents, m := Finset.sum_le_sum (fun e _ => hm n hn hprod e)
    _ = exponents.card * m := by simp
    _ ≤ d * m := Nat.mul_le_mul_right m (hd n hn hprod)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1_H1_R1

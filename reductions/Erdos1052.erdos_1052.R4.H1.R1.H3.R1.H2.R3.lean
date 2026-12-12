import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R3

/- For each common prime p, the residue of q satisfies q^e = -1 modulo p.
Its multiplicative order therefore divides 2e. Count the orders that occur,
then count primes realizing any one order. -/

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
      let primes := (Nat.gcd s (1 + q ^ n.factorization q)).primeFactors
      (primes.image (fun p => orderOf (q : ZMod p))).card ≤ A

def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
      let primes := (Nat.gcd s (1 + q ^ n.factorization q)).primeFactors
      ∀ d : ℕ, (primes.filter (fun p => orderOf (q : ZMod p) = d)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨C, hC⟩
  refine ⟨A * C, fun n hn q hq hodd he => ?_⟩
  let s := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p
  let primes := (Nat.gcd s (1 + q ^ n.factorization q)).primeFactors
  let ord := fun p : ℕ => orderOf (q : ZMod p)
  let orders := primes.image ord
  let fiber := fun d => primes.filter (fun p => ord p = d)
  change primes.card ≤ A * C
  calc
    primes.card ≤ (orders.biUnion fiber).card := by
      apply Finset.card_le_card
      intro p hp
      exact Finset.mem_biUnion.mpr ⟨ord p, Finset.mem_image_of_mem ord hp,
        Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    _ ≤ orders.card * C := Finset.card_biUnion_le_card_mul _ _ C
      (fun d _ => hC n hn q hq hodd he d)
    _ ≤ A * C := Nat.mul_le_mul_right C (hA n hn q hq hodd he)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H2_R3

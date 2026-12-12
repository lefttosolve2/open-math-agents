import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R4 of step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R4

-- Count suppliers in the unitary divisor sum by their contributions at p and at 2.
def H1 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → p ≠ 2 →
    (n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q)).card ≤
      min (n.factorization p) (n.factorization 2 + 2)

-- Only simultaneous growth of the two prime exponents needs to be excluded.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      min (n.factorization p) (n.factorization 2 + 2) ≤ B

-- Fermat reduction of the exponent in a supplier test.
def H3 : Prop :=
  ∀ p q e : ℕ, p.Prime → q.Prime → q ≠ p →
    p ∣ 1 + q ^ (e % (p - 1)) → p ∣ 1 + q ^ e

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2.H2 := by
  classical
  intro hcount hbudget hlift
  obtain ⟨B, hB⟩ := hbudget
  refine ⟨B + B, fun n hn hfour p hp hodd => ?_⟩
  let S := n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q)
  have hs : S.card ≤ B := (hcount n p hn hp hodd).trans (hB n hn hfour p hp hodd)
  have bound (P : ℕ → Prop) [DecidablePred P] :
      (n.primeFactors.filter (fun q => q ≠ p ∧ P q ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ B := by
    apply le_trans _ hs
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hqmem, hne, _, hd⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqmem,
      hlift p q _ hp (Nat.prime_of_mem_primeFactors hqmem) hne hd⟩
  apply Nat.add_le_add (bound (fun q => Odd (n.factorization q % (p - 1))))
  split
  · exact bound (fun q => Even (n.factorization q % (p - 1)))
  · exact Nat.zero_le _

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R4

import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R2

/-! Reduce the Fermat index bound to a bound on repeated prime divisors of the odd part. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R2_H2_R1

/-- Raising the Fermat base to an odd multiple of p supplies a second factor of p. -/
def H1 : Prop :=
  ∀ a p : ℕ, 0 < a → p.Prime →
    p ∣ 2 ^ (2 ^ a.factorization 2) + 1 → p ∣ ordCompl[2] a →
    p ^ 2 ∣ 2 ^ a + 1

/-- The order of two modulo a prime divisor of the t-th Fermat number is
twice the exponent in that number. In particular the following bound holds. -/
def H2 : Prop :=
  ∀ t p : ℕ, p.Prime → p ∣ 2 ^ (2 ^ t) + 1 → t ≤ p

/-- Bound the repeated odd prime factors which divide the even-part exponent,
divide its associated unitary sum, and occur in the Fermat sequence. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    let a := n.factorization 2
    p.Prime → p ∣ ordCompl[2] a → p ^ 2 ∣ n / 2 ^ a →
    p ∣ 2 ^ a + 1 → (∃ t : ℕ, p ∣ 2 ^ (2 ^ t) + 1) → p ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R2.H2 := by
  intro liftPrime indexBound primeBound
  obtain ⟨B, bound⟩ := primeBound
  refine ⟨B, ?_⟩
  intro n hn ha hd
  dsimp only
  intro hc hw
  obtain ⟨p, hp, hF, hOdd⟩ := hw
  rw [← Nat.factorization_def n Nat.prime_two] at ha hd
  have hsq := liftPrime (n.factorization 2) p ha hp hF hOdd
  exact (indexBound _ p hp hF).trans
    (bound n p hn hc hp hOdd (hsq.trans hd)
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq) ⟨_, hF⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R2_H2_R1

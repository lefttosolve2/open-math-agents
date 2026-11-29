import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R2

/-! Bound the Fermat index by a prime whose square divides the odd part. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R2_H2_R1

/-- A repeated prime of a Fermat number is a base-two Wieferich prime.
The order of two modulo this prime is twice the exponent in the Fermat number. -/
def H1 : Prop :=
  ∀ s : ℕ, ¬ Squarefree (2 ^ (2 ^ s) + 1 : ℕ) →
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ 2 ^ (2 ^ s) + 1 ∧
      2 ^ (p - 1) % (p ^ 2) = 1 ∧ 2 ^ (s + 1) ∣ p - 1

/-- The Fermat factor at the two-adic valuation of a positive exponent
divides two to that exponent plus one, by the odd quotient factorization. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < padicValNat 2 n →
    2 ^ (2 ^ ((n.factorization 2).factorization 2)) + 1 ∣
      2 ^ padicValNat 2 n + 1

/-- The finiteness question restricted to repeated Wieferich prime factors
of the odd part that occur squared in some Fermat number. -/
def H3 : Prop :=
  ∃ P : Finset ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    p.Prime → p ^ 2 ∣ n / 2 ^ padicValNat 2 n →
    2 ^ (p - 1) % (p ^ 2) = 1 →
    (∃ j : ℕ, p ^ 2 ∣ 2 ^ (2 ^ j) + 1) → p ∈ P

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R2.H2 := by
  intro hF hdiv hfinite
  obtain ⟨P, hP⟩ := hfinite
  refine ⟨P.sup id, ?_⟩
  intro n hn ha hodd
  dsimp only
  intro hcard hns
  obtain ⟨p, hp, hsq, hw, hord⟩ := hF _ hns
  have hmem := hP n p hn hcard hp (hsq.trans ((hdiv n ha).trans hodd)) hw ⟨_, hsq⟩
  have hbound : p ≤ P.sup id := Finset.le_sup (f := id) hmem
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  have hpow := Nat.le_of_dvd hpos hord
  have hgrowth := @Nat.lt_two_pow_self ((n.factorization 2).factorization 2 + 1)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R2_H2_R1

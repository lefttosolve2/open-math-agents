import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2_H2_R1

/-- An odd prime power in a component sum divides the unitary perfect number
and the full component sum when the exponent is extended by an odd factor. -/
def H1 : Prop :=
  ∀ n r q d k t : ℕ, Erdos1052.IsUnitaryPerfect n → r ∈ n.primeFactors →
    q.Prime → q ≠ 2 → n.factorization r = d * (2 * k + 1) →
    q ^ t ∣ 1 + r ^ d → q ^ t ∣ n ∧ q ^ t ∣ 1 + r ^ n.factorization r

/-- Bound the number of distinct primes when a single component supplies a repeated odd prime
whose square also divides the corresponding Fermat difference
and the two-adic exponent is coprime to its component sum. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    (∃ r ∈ n.primeFactors, ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ∧
      q ^ 2 ∣ 1 + r ^ n.factorization r ∧ r ^ (q - 1) ≡ 1 [MOD q ^ 2]) → n.primeFactors.card ≤ B

/-- Squaring a residue equal to minus one and raising to a multiple
of the resulting period gives one. -/
def H3 : Prop :=
  ∀ r q d : ℕ, q ^ 2 ∣ 1 + r ^ d → 2 * d ∣ q - 1 →
    r ^ (q - 1) ≡ 1 [MOD q ^ 2]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2.H2 := by
  rintro hdiv ⟨B, hB⟩ hperiod
  have hf := (Set.finite_Iic B).biUnion fun j _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors j
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn hc r hr q d k hq ho he hp hs
  obtain ⟨hnq, hrq⟩ := hdiv n r q d k 2 hn hr hq ho he hs
  have hb := hB n hn hc ⟨r, hr, q, hq, ho, hnq, hrq, hperiod r q d hs hp⟩
  exact hA ⟨n, Set.mem_biUnion (Set.mem_Iic.mpr hb) ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2_H2_R1

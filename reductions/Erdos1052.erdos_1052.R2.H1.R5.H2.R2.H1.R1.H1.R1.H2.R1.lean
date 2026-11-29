import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H2_R1

-- Bound the support size in the presence of a collision above a fixed threshold.
def H1 : Prop :=
  ∃ T K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ T < p ∧
      ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, q ≠ r ∧
        p ∣ 1 + q ^ n.factorization q ∧ p ∣ 1 + r ^ n.factorization r) →
    n.primeFactors.card ≤ K

-- Fixed-support-size finiteness for unitary perfect numbers.
def H2 : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ K → n ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1.H2 := by
  rintro ⟨T, K, hK⟩ h
  obtain ⟨M, hM⟩ := h K
  refine ⟨max T (1 + M), ?_⟩
  intro n hn hf q hq r hr hne p hp ho hdiv hrdiv
  by_cases hsmall : p ≤ T
  · exact hsmall.trans (le_max_left _ _)
  have hcount := hK n hn hf ⟨p, hp, ho, Nat.lt_of_not_ge hsmall,
    q, hq, r, hr, hne, hdiv, hrdiv⟩
  have hpow := Nat.ordProj_dvd n q
  have hle : q ^ n.factorization q ≤ n := Nat.le_of_dvd hn.2 hpow
  exact (Nat.le_of_dvd (by omega) hdiv).trans
    ((Nat.add_le_add_left (hle.trans (hM n hn hcount)) 1).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H2_R1

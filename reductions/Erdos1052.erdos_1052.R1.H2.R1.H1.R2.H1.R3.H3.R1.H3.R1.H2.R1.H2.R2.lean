import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1_H2_R2

-- Cancel the dyadic unitary factor and record the resulting odd multiplier.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∃ t : ℕ, Odd t ∧
      n = 2 ^ a * ((2 ^ a + 1) * t) ∧
      (∑ d ∈ Erdos1052.properUnitaryDivisors ((2 ^ a + 1) * t), d) + t =
        2 ^ a * t

-- Bound the Mersenne coefficient in the proper divisor sum of an odd multiple
-- of the corresponding Fermat-type factor, under the square divisor sieve.
def H2 : Prop :=
  ∃ A : ℕ, ∀ a t : ℕ, Odd t →
    (∑ d ∈ Erdos1052.properUnitaryDivisors ((2 ^ a + 1) * t), d) + t =
      2 ^ a * t →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ (2 ^ a + 1) * t → 128 ≤ q) →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ (2 ^ a + 1) * t ∧
      p ≤ 526 * (a + 1) * (a + 4)) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1.H2 := by
  intro hfactor hgap
  obtain ⟨A, hA⟩ := hgap
  refine ⟨A, ?_⟩
  intro n hn hs p hp hodd hd hb
  obtain ⟨t, ht, he, hsum⟩ := hfactor n hn
  apply hA (padicValNat 2 n) t ht hsum
  · intro q hq ho hdiv
    apply hs q hq ho
    exact he ▸ dvd_trans hdiv (dvd_mul_left _ _)
  · refine ⟨p, hp, hodd, ?_, hb⟩
    have hc : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (by
      intro h
      exact hodd ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one))
    have hcop := (hc.pow_left 2).pow_right (padicValNat 2 n)
    apply hcop.dvd_of_dvd_mul_left
    exact he ▸ hd

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1_H2_R2

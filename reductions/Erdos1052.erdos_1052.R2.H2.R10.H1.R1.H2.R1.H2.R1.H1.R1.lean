import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ a : ℕ, (a.factorization 2 = 2 ∧ 92 ≤ a ∧
      ∀ p ∈ ({3, 5, 7, 11, 13, 17, 19, 29, 31, 59} : Finset ℕ), ¬ p ∣ a) →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 ∧
      q ∉ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ) ∧
      q ∉ ({17} : Finset ℕ)) →
      (2 ^ a + 1) * 4194304 * (∏ q ∈ S, (q + 1)) =
        2 ^ (a + 1) * 2956113 * (∏ q ∈ S, q) → S.card ≤ B

def H2 : Prop :=
  ∀ B c d : ℕ, 0 < c → 0 < d →
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ B ∧ (∀ q ∈ S, 0 < q) ∧
      (2 ^ a + 1) * c * (∏ q ∈ S, (q + 1)) =
        2 ^ (a + 1) * d * (∏ q ∈ S, q)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨B, bound⟩ finite
  apply (finite B 4194304 2956113 (by decide) (by decide)).subset
  rintro a ⟨shape, S, primes, eqn⟩
  exact ⟨S, bound a shape S primes eqn, fun q hq => (primes q hq).1.pos, eqn⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R1_H2_R1_H1_R1

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R1_H2_R1_H2_R1

/- A uniform bound on the number of residual primes in a solution. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    (a.factorization 2 = 3 ∧ 40 ≤ a ∧
      ∀ p ∈ ({3, 7, 11, 17, 29, 31} : Finset ℕ), ¬ p ∣ a) →
    (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 ∧
      q ∉ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ) ∧
      q ∉ ({257, 43, 11} : Finset ℕ)) →
    (2 ^ a + 1) * 67108864 * (∏ q ∈ S, (q + 1)) =
        2 ^ (a + 1) * 44689473 * (∏ q ∈ S, q) → S.card ≤ k

/- With boundedly many odd factors, a limiting product of successor ratios
has odd denominator, whereas C divided by D has even denominator. -/
def H2 : Prop :=
  ∀ (k C D : ℕ), Odd C → Even D → 0 < D →
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ k ∧ (∀ q ∈ S, Odd q) ∧
      (2 ^ a + 1) * D * (∏ q ∈ S, (q + 1)) =
        2 ^ a * C * (∏ q ∈ S, q)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨k, bound⟩ finiteRatios
  apply (finiteRatios k 44689473 33554432 (by decide) (by decide) (by decide)).subset
  rintro a ⟨shape, S, good, eqn⟩
  refine ⟨S, bound a S shape good eqn, ?_, ?_⟩
  · intro q hq
    exact (good q hq).1.odd_of_ne_two (good q hq).2.1
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    convert eqn using 1 <;> ring

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R1_H2_R1_H2_R1

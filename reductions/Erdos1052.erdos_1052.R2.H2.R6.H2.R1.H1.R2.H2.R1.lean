import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) ≤ 1 / 100 →
    ∃ K : ℕ, ∀ a : ℕ, let b := 2 ^ a * c
                      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
                      5 ≤ a → (8 ∣ a ∨ (2 ∣ a ∧ ¬ 4 ∣ a ∧ ¬ 5 ∣ a)) →
                        ∀ S : Finset ℕ, 3 ∈ S → (∃ q ∈ S, 3 ∣ (1 + q)) →
                          4 ≤ S.card → S ⊆ Finset.Icc 3 u →
                          (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
                          u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
                          S.card ≤ K

-- With at most K factors, the products of (1 + 1/p) have a gap
-- immediately below any prescribed positive ratio.
def H2 : Prop :=
  ∀ M N K : ℕ, 0 < M → 0 < N →
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, 0 < p) ∧
      ((2 ^ a + 1) * M) * (∏ p ∈ S, (1 + p)) =
        (2 ^ a * N) * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2.H2 := by
  intro bound gap c hc hp hthree hmass
  obtain ⟨K, hK⟩ := bound c hc hp hthree hmass
  let M := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hM : 0 < M := Finset.prod_pos fun _ _ => by positivity
  apply (gap M (2*c) K hM (Nat.mul_pos (by decide) hc.pos)).subset
  rintro a ⟨ha, hclass, S, h3, hq, hcard, hsub, hpr, heq⟩
  refine ⟨S, hK a ha hclass S h3 hq hcard hsub hpr heq,
    fun p h => (hpr p h).1.pos, ?_⟩
  rw [FixedCoreIsolatedThree.sigma_power_two_times (by omega : 0 < a) hc hc.pos.ne'] at heq
  simpa [M, mul_left_comm, mul_comm, mul_assoc] using heq

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H1_R2_H2_R1

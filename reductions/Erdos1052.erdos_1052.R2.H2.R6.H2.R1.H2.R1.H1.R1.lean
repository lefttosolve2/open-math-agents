import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1_H1_R1

-- Each exceptional prime contributes to the valuation of the product of successors.
def H1 : Prop :=
  ∀ (r c a u : ℕ) (S : Finset ℕ), r.Prime → r ≠ 2 → c ≠ 0 →
    (∀ p ∈ S, p.Prime) →
    u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p →
    (S.filter (fun p => r ∣ 1 + p)).card ≤ c.factorization r + 1

-- Bound the complementary support with a fixed budget of exceptional primes.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∀ M : ℕ, ∃ L : ℕ, ∀ (a : ℕ) (T E : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ T.card + E.card → E.card ≤ M →
      Disjoint T E → T ∪ E ⊆ Finset.Icc 3 u →
      (∀ p ∈ T ∪ E, p.Prime ∧ ¬ p ∣ b) →
      (∀ p ∈ T, ¬ 3 ∣ 1 + p) → (∀ p ∈ E, 3 ∣ 1 + p) →
      u * ((∏ p ∈ T, (1 + p)) * ∏ p ∈ E, (1 + p)) =
        (2 * b) * ((∏ p ∈ T, p) * ∏ p ∈ E, p) → T.card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1.H1 := by
  intro budget residual c hc hpow hthree hmass
  let M := c.factorization 3 + 1
  obtain ⟨L, hL⟩ := residual c hc hpow hthree hmass M
  refine ⟨L + M, ?_⟩
  intro a b u S ha hcard hsub hp hbal
  let T := S.filter (fun p => ¬ 3 ∣ 1 + p)
  let E := S.filter (fun p => 3 ∣ 1 + p)
  have hd : Disjoint T E := by
    apply Finset.disjoint_left.mpr
    intro p ht he
    exact (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp he).2
  have hu : T ∪ E = S := by
    ext p
    simp [T, E]
    tauto
  have hsum := Finset.card_union_of_disjoint hd
  rw [hu] at hsum
  have he : E.card ≤ M :=
    budget 3 c a u S (by decide) (by decide) hc.pos.ne' (fun p h => (hp p h).1) hbal
  have ht := hL a T E ha (by omega) he hd (by rwa [hu]) (by rwa [hu])
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2) (by
      simpa only [← Finset.prod_union hd, hu] using hbal)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R1_H2_R1_H1_R1

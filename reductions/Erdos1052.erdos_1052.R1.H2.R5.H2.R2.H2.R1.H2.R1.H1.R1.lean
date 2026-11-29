import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R1_H2_R1_H1_R1

/-- Bound the number of distinct multiplicative orders occurring in one component. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n p c r s : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → p ∈ n.primeFactors → 7 ≤ p →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) →
    n.factorization p = 1 → p + 1 = 2 ^ c → 3 ≤ c → Odd c → c ≤ a →
    4 ∣ a → ¬ 3 ∣ n → ¬ 5 ∣ n →
    (∀ q ∈ n.primeFactors, ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q) →
    r ∈ n.primeFactors → p < r → r % 3 = 2 →
    2 ^ (padicValNat 2 a + 1) ∣ r - 1 →
    Odd ((1 + 2 ^ a).factorization r) → Even (n.factorization r) →
    s ∈ n.primeFactors → p < s → s ≠ r → r ∣ 1 + s ^ n.factorization s →
    ∀ q ∈ n.primeFactors,
      let T := (1 + q ^ n.factorization q).primeFactors
      let ord := fun t : ℕ => orderOf (q : ZMod t)
      (T.image ord).card ≤ B

/-- Bound the multiplicity of any one order among prime divisors of one component. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n p c r s : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → p ∈ n.primeFactors → 7 ≤ p →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) →
    n.factorization p = 1 → p + 1 = 2 ^ c → 3 ≤ c → Odd c → c ≤ a →
    4 ∣ a → ¬ 3 ∣ n → ¬ 5 ∣ n →
    (∀ q ∈ n.primeFactors, ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q) →
    r ∈ n.primeFactors → p < r → r % 3 = 2 →
    2 ^ (padicValNat 2 a + 1) ∣ r - 1 →
    Odd ((1 + 2 ^ a).factorization r) → Even (n.factorization r) →
    s ∈ n.primeFactors → p < s → s ≠ r → r ∣ 1 + s ^ n.factorization s →
    ∀ q ∈ n.primeFactors,
      let T := (1 + q ^ n.factorization q).primeFactors
      let ord := fun t : ℕ => orderOf (q : ZMod t)
      ∀ d ∈ T.image ord, (T.filter (fun t => ord t = d)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  rintro ⟨K, hk⟩ ⟨M, hmult⟩
  refine ⟨K * M, ?_⟩
  intro n p c r s hn a hsq hp hp7 hmin he hc hc3 ho hca h4 h3 h5 hall hr hpr hm hd hor her hs hps hsr hdiv q hq
  have hK := hk n p c r s hn hsq hp hp7 hmin he hc hc3 ho hca h4 h3 h5 hall hr hpr hm hd hor her hs hps hsr hdiv q hq
  have hM := hmult n p c r s hn hsq hp hp7 hmin he hc hc3 ho hca h4 h3 h5 hall hr hpr hm hd hor her hs hps hsr hdiv q hq
  let T := (1 + q ^ n.factorization q).primeFactors
  let ord := fun t : ℕ => orderOf (q : ZMod t)
  let fiber := fun d : ℕ => T.filter (fun t => ord t = d)
  have cover : T ⊆ (T.image ord).biUnion fiber := by
    intro t ht
    exact Finset.mem_biUnion.mpr ⟨ord t, Finset.mem_image_of_mem ord ht,
      Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
  calc
    T.card ≤ ((T.image ord).biUnion fiber).card := Finset.card_le_card cover
    _ ≤ ∑ d ∈ T.image ord, (fiber d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ T.image ord, M := Finset.sum_le_sum hM
    _ = (T.image ord).card * M := by simp
    _ ≤ K * M := Nat.mul_le_mul_right M hK

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R1_H2_R1_H1_R1

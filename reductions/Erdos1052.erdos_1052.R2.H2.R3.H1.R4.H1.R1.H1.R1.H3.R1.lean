import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1

open scoped Classical

-- Count the distinct orders of two carried by the selected prime divisors.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ((S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)).image (fun p : ℕ => orderOf (2 : ZMod p))).card ≤ K

-- Bound the multiplicity of each fixed order, uniformly in that order.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ d : ℕ, ((S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)).filter (fun p => orderOf (2 : ZMod p) = d)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1.H3 := by
  classical
  intro orders fibers c hc hpow
  obtain ⟨A, hA⟩ := orders c hc hpow
  obtain ⟨B, hB⟩ := fibers c hc hpow
  refine ⟨A*B, ?_⟩
  intro t S a b u ha hs hsub hp he
  let T := S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
  let ord := fun p : ℕ => orderOf (2 : ZMod p)
  have him : (T.image ord).card ≤ A := hA t S ha hs hsub hp he
  have hf : ∀ d, (T.filter (fun p => ord p = d)).card ≤ B := hB t S ha hs hsub hp he
  change T.card ≤ A*B
  calc
    T.card = ∑ d ∈ T.image ord, (T.filter (fun p => ord p = d)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro p ht
      exact Finset.mem_image_of_mem ord ht
    _ ≤ ∑ _d ∈ T.image ord, B := Finset.sum_le_sum fun d _ => hf d
    _ ≤ A*B := by simpa using Nat.mul_le_mul_right B him

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1

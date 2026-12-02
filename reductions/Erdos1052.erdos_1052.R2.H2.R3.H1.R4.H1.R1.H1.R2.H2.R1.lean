import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R2_H2_R1

open scoped Classical

-- Count the distinct orders represented among the prime divisors.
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
        (p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)).image (fun p : ℕ => orderOf (2 : ZMod p))).card ≤ K

-- Bound the multiplicity within a single prescribed order.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ d : ℕ, (S.filter (fun p => orderOf (2 : ZMod p) = d ∧
        ((p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R2.H2 := by
  classical
  intro ho hf c hc hpow
  obtain ⟨A, hA⟩ := ho c hc hpow
  obtain ⟨B, hB⟩ := hf c hc hpow
  refine ⟨A * B, ?_⟩
  intro t S a b u ha hcard hsub hp heq
  let P := fun p : ℕ =>
    (p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1
  let T := S.filter P
  let f := fun p : ℕ => orderOf (2 : ZMod p)
  have hi : (T.image f).card ≤ A := hA t S ha hcard hsub hp heq
  have hb (d : ℕ) : (T.filter (fun p => f p = d)).card ≤ B := by
    apply le_trans (Finset.card_le_card ?_) (hB t S ha hcard hsub hp heq d)
    intro p hm
    obtain ⟨ht, hd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hs, hP⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hs, hd, hP⟩
  change T.card ≤ A * B
  calc
    T.card = ∑ d ∈ T.image f, (T.filter (fun p => f p = d)).card :=
      Finset.card_eq_sum_card_fiberwise (fun p hm => Finset.mem_image_of_mem f hm)
    _ ≤ ∑ _d ∈ T.image f, B := Finset.sum_le_sum (fun d _ => hb d)
    _ = (T.image f).card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B hi

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R2_H2_R1

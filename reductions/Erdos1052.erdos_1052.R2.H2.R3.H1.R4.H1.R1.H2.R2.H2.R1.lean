import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H2_R2_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun r => ∃ p ∈ S, (¬ p ∣ 2 ^ a + 1) ∧
        (∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ≠ p ∧ (t ∣ c ∨ t ∈ S) ∧ p * t ∣ 1 + r) ∧
        (let q := ordCompl[2] (1 + p)
         q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1))).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ r ∈ S, (S.filter (fun p => (¬ p ∣ 2 ^ a + 1) ∧
        (∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ≠ p ∧ (t ∣ c ∨ t ∈ S) ∧ p * t ∣ 1 + r) ∧
        (let q := ordCompl[2] (1 + p)
         q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H2_R2.H2 := by
  classical
  intro hw hf c hc hpow
  obtain ⟨A, hA⟩ := hw c hc hpow
  obtain ⟨B, hB⟩ := hf c hc hpow
  refine ⟨A * B, ?_⟩
  intro a S b u ha hn hs hp he
  let R (r p : ℕ) : Prop := (¬ p ∣ 2 ^ a + 1) ∧
        (∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ≠ p ∧ (t ∣ c ∨ t ∈ S) ∧ p * t ∣ 1 + r) ∧
        (let q := ordCompl[2] (1 + p)
         q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
  let W := S.filter (fun r => ∃ p ∈ S, R r p)
  let F := fun r => S.filter (R r)
  have hwc : W.card ≤ A := hA a S ha hn hs hp he
  have hfc : ∀ r ∈ W, (F r).card ≤ B := fun r hr =>
    hB a S ha hn hs hp he r (Finset.mem_filter.mp hr).1
  apply le_trans _ ((Finset.card_biUnion_le_card_mul W F B hfc).trans
    (Nat.mul_le_mul_right B hwc))
  apply Finset.card_le_card
  intro p h
  obtain ⟨hpS, ⟨hseed, r, hr, ht⟩, hq⟩ := Finset.mem_filter.mp h
  have hR : R r p := ⟨hseed, ht, hq⟩
  exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, p, hpS, hR⟩,
    Finset.mem_filter.mpr ⟨hpS, hR⟩⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H2_R2_H2_R1

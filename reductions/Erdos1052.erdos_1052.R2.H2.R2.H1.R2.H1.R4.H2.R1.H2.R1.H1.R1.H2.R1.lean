import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H1_R1_H2_R1

-- A pair at the same first exponent bounds the number of singleton components.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ e l : ℕ, l.Prime → Odd l → a = e * l →
      (l ∣ c ∨ l.Coprime (2 ^ e + 1)) →
      ∀ d p r : ℕ, d ≤ e → p ∈ S → r ∈ S → p ≠ r →
        max A c < p → max A c < r → p ∣ 2 ^ e + 1 → r ∣ 2 ^ e + 1 →
        p ∣ 2 ^ d + 1 → r ∣ 2 ^ d + 1 →
        (∀ i < d, ¬ p ∣ 2 ^ i + 1) → (∀ i < d, ¬ r ∣ 2 ^ i + 1) →
        S.card ≤ K

-- Fixed component count gives a uniform size bound in the balance equation.
def H2 : Prop :=
  ∀ c K : ℕ, Odd c → ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    S.card ≤ K → (∀ p ∈ S, 0 < p) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    ∀ p ∈ S, p ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H1_R1.H2 := by
  intro collision bounded c hc hf
  obtain ⟨A, K, hK⟩ := collision c hc hf
  obtain ⟨M, hM⟩ := bounded c K hc
  refine ⟨max A M, ?_⟩
  intro a S b u ha hn hsub hs hbal e l hl ho he hram d hde
  apply Finset.card_le_one.mpr
  intro p hp r hr
  obtain ⟨hp, hpbig, hpe, hpd, hpi⟩ := Finset.mem_filter.mp hp
  obtain ⟨hr, hrbig, hre, hrd, hri⟩ := Finset.mem_filter.mp hr
  by_contra hne
  have hk := hK a S ha hn hsub hs hbal e l hl ho he hram d p r hde hp hr hne
    (by omega) (by omega) hpe hre hpd hrd
    (fun i hi => hpi i (Finset.mem_range.mpr hi))
    (fun i hi => hri i (Finset.mem_range.mpr hi))
  have hsmall := hM a S hk (fun q hq => (hs q hq).1.pos) hbal p hp
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H1_R1_H2_R1

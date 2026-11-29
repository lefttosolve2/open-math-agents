import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H1_R1

-- All sufficiently large primes of the lower factor first occur at a single exponent.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ e l : ℕ, l.Prime → Odd l → a = e * l →
      (l ∣ c ∨ l.Coprime (2 ^ e + 1)) →
      ∃ d : ℕ, ∀ p ∈ S, p ∣ 2 ^ e + 1 → max B c < p →
        p ∣ 2 ^ d + 1 ∧ ∀ i < d, ¬ p ∣ 2 ^ i + 1

-- Each first-occurrence exponent in a lower factor contributes at most one large prime.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ e l : ℕ, l.Prime → Odd l → a = e * l →
      (l ∣ c ∨ l.Coprime (2 ^ e + 1)) →
      ∀ d : ℕ, d ≤ e →
        (S.filter fun p => max B c < p ∧ p ∣ 2 ^ e + 1 ∧ p ∣ 2 ^ d + 1 ∧
          ∀ i ∈ Finset.range d, ¬ p ∣ 2 ^ i + 1).card ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1.H1 := by
  intro level sparse c hc hf
  obtain ⟨A, hA⟩ := level c hc hf
  obtain ⟨B, hB⟩ := sparse c hc hf
  refine ⟨max A B, ?_⟩
  intro a S b u ha hcard hsub hs hbal e l hl ho he hram p hp r hr hpe hre hpg hrg
  obtain ⟨d, hd⟩ := hA a S ha hcard hsub hs hbal e l hl ho he hram
  obtain ⟨hpd, hpi⟩ := hd p hp hpe (by omega)
  obtain ⟨hrd, hri⟩ := hd r hr hre (by omega)
  have hde : d ≤ e := le_of_not_gt fun h => hpi e h hpe
  have h := hB a S ha hcard hsub hs hbal e l hl ho he hram d hde
  apply Finset.card_le_one.mp h
  · exact Finset.mem_filter.mpr ⟨hp, by omega, hpe, hpd, fun i hi => hpi i (Finset.mem_range.mp hi)⟩
  · exact Finset.mem_filter.mpr ⟨hr, by omega, hre, hrd, fun i hi => hri i (Finset.mem_range.mp hi)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H1_R1

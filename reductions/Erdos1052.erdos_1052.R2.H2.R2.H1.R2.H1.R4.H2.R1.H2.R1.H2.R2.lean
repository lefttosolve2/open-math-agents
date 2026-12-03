import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1

/-! Reduce mixed prime bounds to a support-size estimate and bounded-size exponent finiteness. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R2

-- Simultaneous growth of the support size and both mixed prime divisors is bounded.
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
      ∀ p ∈ S, ∀ r ∈ S, p ∣ 2 ^ e + 1 →
        r ∣ (2 ^ a + 1) / (2 ^ e + 1) → ¬ r ∣ 2 ^ e + 1 →
        min S.card (min p r) ≤ B

-- With bounded support size the balance equation bounds the two-adic exponent.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ K : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      S.card ≤ K → a ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1.H2 := by
  intro mixed bounded c hc hf
  obtain ⟨K, hK⟩ := mixed c hc hf
  obtain ⟨A, hA⟩ := bounded c hc hf K
  refine ⟨max K (2 ^ A + 1), ?_⟩
  intro a S b u ha hn hs hp heq e l hl ho hel hram
  by_cases hsize : S.card ≤ K
  · left
    intro p _ hdiv
    have hab := hA a S ha hn hs hp heq hsize
    have hea : e ≤ a := hel ▸ Nat.le_mul_of_pos_right e hl.pos
    have hpow : 2 ^ e ≤ (2 : ℕ) ^ A := Nat.pow_le_pow_right (by decide) (hea.trans hab)
    have := Nat.le_of_dvd (by positivity) hdiv
    omega
  · by_contra! h
    obtain ⟨⟨p, hps, hpd, hpl⟩, ⟨r, hrs, hrd, hrn, hrl⟩⟩ := h
    have := hK a S ha hn hs hp heq e l hl ho hel hram p hps r hrs hpd hrd hrn
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R2

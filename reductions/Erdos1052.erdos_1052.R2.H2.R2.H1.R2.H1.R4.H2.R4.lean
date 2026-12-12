import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R4.H2.R4 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R4.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R4

-- Pass from an arbitrary proper odd-index divisor to a prime-index lift.
-- A ramified lift forces a repeated prime in the seed, hence a factor of c.
def H1 : Prop :=
  ∀ a d p c : ℕ, ∀ S : Finset ℕ, 0 < d → d < a → d ∣ a →
    Odd (a / d) → p ∣ 2 ^ d + 1 →
    (∀ q ∈ S, q.Prime) → (2 ^ a + 1) ∣ c * ∏ q ∈ S, q →
    ∃ e l : ℕ, l.Prime ∧ Odd l ∧ a = e * l ∧
      (l ∣ c ∨ l.Coprime (2 ^ e + 1)) ∧ p ∣ 2 ^ e + 1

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
      ∀ p ∈ S, ∀ r ∈ S, p ≠ r → c < p → c < r →
      p * r ∣ 2 ^ a + 1 → p ∣ 2 ^ e + 1 → min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4.H2 := by
  intro lift bound c hc hfac
  obtain ⟨B, hB⟩ := bound c hc hfac
  refine ⟨B, ?_⟩
  intro a S b u ha hcard hsub hS hbal p hp r hr hne hpc hrc hpair himp
  obtain ⟨d, hda, hd, hlt, hodd, hpd, _⟩ := himp
  have hseed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility
    (by omega : 0 < a) hc S hbal
  obtain ⟨e, l, hl, hlo, he, hram, hpe⟩ :=
    lift a d p c S hd hlt hda hodd hpd (fun q hq => (hS q hq).1)
      ((dvd_mul_right _ _).trans hseed)
  exact hB a S ha hcard hsub hS hbal e l hl hlo he hram p hp r hr hne hpc hrc hpair hpe

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R4

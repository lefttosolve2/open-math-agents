import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1

-- Above a core-dependent cutoff, the lower factor has at most one support prime.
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
      ∀ p ∈ S, ∀ r ∈ S, p ∣ 2 ^ e + 1 → r ∣ 2 ^ e + 1 →
        max B c < p → max B c < r → p = r

-- For each lift, all large support primes lie on at most one side:
-- the lower factor, or the primes introduced by the quotient.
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
      (∀ p ∈ S, p ∣ 2 ^ e + 1 → p ≤ max B c) ∨
      (∀ r ∈ S, r ∣ (2 ^ a + 1) / (2 ^ e + 1) → ¬ r ∣ 2 ^ e + 1 → r ≤ max B c)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1.H2 := by
  intro unique side c hc hfac
  obtain ⟨A, hA⟩ := unique c hc hfac
  obtain ⟨D, hD⟩ := side c hc hfac
  refine ⟨max (max A c) (max D c), ?_⟩
  intro a S b u ha hcard hsub hS hbal e l hl ho he hram p hp r hr hne _ _ hpair hpe
  by_contra! hlarge
  rcases lt_min_iff.mp hlarge with ⟨hpbig, hrbig⟩
  have hbase : 2 ^ e + 1 ∣ 2 ^ a + 1 := by
    simpa only [he, pow_mul, one_pow] using ho.nat_add_dvd_pow_add_pow (2 ^ e) 1
  by_cases hre : r ∣ 2 ^ e + 1
  · exact hne (hA a S ha hcard hsub hS hbal e l hl ho he hram p hp r hr hpe hre
      (by omega) (by omega))
  · have hrfull := (dvd_mul_left r p).trans hpair
    rw [← Nat.div_mul_cancel hbase] at hrfull
    have hrquot := ((hS r hr).1.dvd_mul.mp hrfull).resolve_right hre
    rcases hD a S ha hcard hsub hS hbal e l hl ho he hram with h | h
    · have := h p hp hpe
      omega
    · have := h r hr hrquot hre
      omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1

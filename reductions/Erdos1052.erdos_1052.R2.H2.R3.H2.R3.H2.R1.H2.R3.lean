import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1

/-!
For an odd squareful core `c`, the smallest prime factor is either `3` or at least `5`,
with the unit core `c = 1` treated separately. The stationary `223 mod 480` chain bound
splits on this arithmetic of `c`; each branch carries one extra digit in its hypothesis.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R3

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.minFac = 3 →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      (∀ i < L, f i % 480 = 223 ∧ f (i + 1) % 480 = 223 ∧ (1 + f i).factorization 2 % 4 = 3) → False

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    5 ≤ c.minFac →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      (∀ i < L, f i % 480 = 223 ∧ f (i + 1) % 480 = 223 ∧ (1 + f i).factorization 2 % 4 = 3) → False

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c = 1 →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      (∀ i < L, f i % 480 = 223 ∧ f (i + 1) % 480 = 223 ∧ (1 + f i).factorization 2 % 4 = 3) → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1.H2 := by
  intro h1 h2 h3 c hc hpow
  by_cases hc1 : c = 1
  · exact h3 c hc hpow hc1
  · by_cases hm : c.minFac = 3
    · exact h1 c hc hpow hm
    · have h5 : 5 ≤ c.minFac := by
        by_contra! hlt5
        have hltmf : c.minFac < 5 := by omega
        have hp := Nat.minFac_prime hc1
        have hlo := hp.two_le
        rcases (by omega : c.minFac = 2 ∨ c.minFac = 3 ∨ c.minFac = 4) with h2|h3|h4
        · obtain ⟨k, hcodd⟩ := hc
          have hdvd : 2 ∣ c := by rw [← h2]; exact Nat.minFac_dvd c
          rw [hcodd] at hdvd
          cases k <;> simp at hdvd
        · exact hm h3
        · rw [h4] at hp
          exact (by decide : ¬Nat.Prime 4) hp
      exact h2 c hc hpow h5

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R3
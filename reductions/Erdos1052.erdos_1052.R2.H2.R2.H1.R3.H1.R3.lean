import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3

/-!
# Mod-8 Non-Divisibility and Core vs Support Shift Containment for Odd Exponents

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1` by isolating:
- `H1`: Unconditionally, for odd `a ≥ 5`, every simple prime `q ∈ S` dividing `2 ^ a + 1`
  satisfies `¬ (8 ∣ 1 + q)` (since `q % 8 ∈ {1, 3}`), and for `3 < q` this forces
  `1 < ordCompl[2] (1 + q)` as well as either a prime divisor in `c.primeFactors` or full
  containment of odd prime divisors of `1 + q` inside `S`.
- `H2`: Prime-pair bound `B₁` when at least one shift `1 + p` or `1 + r` meets `c.primeFactors`.
- `H3`: Prime-pair bound `B₂` when both shifts have `3 < q`, `¬ (8 ∣ 1 + q)`,
  `1 < ordCompl[2] (1 + q)`, and all odd prime divisors inside `S`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R3

open scoped BigOperators

/-- Unconditional mod-8 non-divisibility, non-Mersenne condition for `3 < q`, and core vs `S`
containment of odd prime divisors of `1 + q`. -/
def H1 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ,
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    Odd c → 5 ≤ a → a % 2 = 1 → S ⊆ Finset.Icc 3 u →
    (∀ x ∈ S, x.Prime ∧ ¬ x ∣ b) →
    u * (∏ x ∈ S, (1 + x)) = (2 * b) * (∏ x ∈ S, x) →
    ∀ q ∈ S, q ∣ 2 ^ a + 1 →
      ¬ (8 ∣ 1 + q) ∧
      (3 < q → 1 < ordCompl[2] (1 + q) ∧
        ((∃ t ∈ c.primeFactors, t ∣ 1 + q) ∨
          (∀ t : ℕ, t.Prime → t ≠ 2 → t ∣ 1 + q → t ∈ S)))

/-- Odd-exponent prime-pair bound when `1 + p` or `1 + r` shares an odd prime with `c`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B₁ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ x ∈ S, x.Prime ∧ ¬ x ∣ b) →
      u * (∏ x ∈ S, (1 + x)) = (2 * b) * (∏ x ∈ S, x) →
      a % 2 = 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      ((∃ t ∈ c.primeFactors, t ∣ 1 + p) ∨ (∃ t ∈ c.primeFactors, t ∣ 1 + r)) →
      min p r ≤ B₁

/-- Odd-exponent prime-pair bound when both shifts have `3 < q`, `¬ (8 ∣ 1 + q)`,
`1 < ordCompl[2] (1 + q)`, and all odd prime divisors in `S`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B₂ : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ x ∈ S, x.Prime ∧ ¬ x ∣ b) →
      u * (∏ x ∈ S, (1 + x)) = (2 * b) * (∏ x ∈ S, x) →
      a % 2 = 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r → ¬ (8 ∣ 1 + p) → ¬ (8 ∣ 1 + r) →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      (∀ t : ℕ, t.Prime → t ≠ 2 → (t ∣ 1 + p ∨ t ∣ 1 + r) → t ∈ S) →
      min p r ≤ B₂

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3.H1 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨B₁, hB₁⟩ := h2 c hc hpow
  obtain ⟨B₂, hB₂⟩ := h3 c hc hpow
  refine ⟨max 3 (max B₁ B₂), ?_⟩
  intro a S
  dsimp only
  intro ha hcard hsub hS heq ha1 p r hp hr hpr hpS hrS hne
  by_cases hp3 : p ≤ 3
  · exact (min_le_left p r).trans (hp3.trans (le_max_left 3 _))
  · by_cases hr3 : r ≤ 3
    · exact (min_le_right p r).trans (hr3.trans (le_max_left 3 _))
    · have hp_gt3 : 3 < p := by omega
      have hr_gt3 : 3 < r := by omega
      have hpdvd : p ∣ 2 ^ a + 1 := (dvd_mul_right p r).trans hpr
      have hrdvd : r ∣ 2 ^ a + 1 := (dvd_mul_left r p).trans hpr
      obtain ⟨hn8p, hp_rest⟩ := h1 c a S hc ha ha1 hsub hS heq p hpS hpdvd
      obtain ⟨hn8r, hr_rest⟩ := h1 c a S hc ha ha1 hsub hS heq r hrS hrdvd
      obtain ⟨hordp, hcasep⟩ := hp_rest hp_gt3
      obtain ⟨hordr, hcaser⟩ := hr_rest hr_gt3
      rcases hcasep with hcp | hSp
      · exact (hB₁ a S ha hcard hsub hS heq ha1 p r hp hr hpr hpS hrS hne hp_gt3 hr_gt3
          (Or.inl hcp)).trans ((le_max_left B₁ B₂).trans (le_max_right 3 _))
      · rcases hcaser with hcr | hSr
        · exact (hB₁ a S ha hcard hsub hS heq ha1 p r hp hr hpr hpS hrS hne hp_gt3 hr_gt3
            (Or.inr hcr)).trans ((le_max_left B₁ B₂).trans (le_max_right 3 _))
        · have hboth : ∀ t : ℕ, t.Prime → t ≠ 2 → (t ∣ 1 + p ∨ t ∣ 1 + r) → t ∈ S :=
            fun t ht ht2 htd => htd.elim (hSp t ht ht2) (hSr t ht ht2)
          exact (hB₂ a S ha hcard hsub hS heq ha1 p r hp hr hpr hpS hrS hne hp_gt3 hr_gt3
            hn8p hn8r hordp hordr hboth).trans ((le_max_right B₁ B₂).trans (le_max_right 3 _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R3

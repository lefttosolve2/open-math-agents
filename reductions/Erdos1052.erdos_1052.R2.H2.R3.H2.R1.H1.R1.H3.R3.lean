import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1

/-!
# Dyadic Support Cap, Unique-Parent Forest Law, and Mod-12 Shift Divisibility (`R3`)

Reduces `Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R1.H3` by isolating three independent structural theorems and enriching the target:
1. `H1`: Global 2-adic support cardinality bound `S.card + c.primeFactors.card ≤ a + 1`.
2. `H2`: Unique-parent forest law (`r ∣ 1 + p₁ ∧ r ∣ 1 + p₂ → p₁ = p₂`) and `(2 ^ a + 1).factorization p ≤ 1`.
3. `H3`: Mod-12 prime residue classification with forced `4 ∣ 1 + p` / `6 ∣ 1 + p` shift divisibility.
4. `H4`: Target bound `Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R1.H3` refined with support cap, unique-parent conservation, and mod-12 shifts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R3

open scoped Classical

/-- Global 2-adic support cardinality cap `S.card + c.primeFactors.card ≤ a + 1`. -/
def H1 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    S.card + c.primeFactors.card ≤ a + 1

/-- Squarefree simple-prime unique-parent law and multiplicity-1 seed cap on `S`. -/
def H2 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    (∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ r ∈ S, r ∣ 1 + p₁ → r ∣ 1 + p₂ → p₁ = p₂) ∧
      (∀ p ∈ S, (2 ^ a + 1).factorization p ≤ 1)

/-- Mod-12 prime residue classification and forced `4 ∣ 1 + p` / `6 ∣ 1 + p` shift divisibility. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    (p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) ∧
      ((p % 12 = 7 ∨ p % 12 = 11) → 4 ∣ 1 + p) ∧
      ((p % 12 = 5 ∨ p % 12 = 11) → 6 ∣ 1 + p)

/-- Target `Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R1.H3` equipped with support cap, unique-parent conservation, and mod-12 shift divisibility. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      S.card + c.primeFactors.card ≤ a + 1 →
      (∀ p₁ ∈ S, ∀ p₂ ∈ S, ∀ r ∈ S, r ∣ 1 + p₁ → r ∣ 1 + p₂ → p₁ = p₂) →
      (∀ p ∈ S, (2 ^ a + 1).factorization p ≤ 1) →
      (∀ p ∈ S, 5 ≤ p →
        (p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) ∧
          ((p % 12 = 7 ∨ p % 12 = 11) → 4 ∣ 1 + p) ∧
          ((p % 12 = 5 ∨ p % 12 = 11) → 6 ∣ 1 + p)) →
      let E := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
      (E.filter (fun q => ∃ s ∈ S, q ∣ ordCompl[2] (1+s) ∧ q < ordCompl[2] (1+s))).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hpS hbal =>
    let h2res := h2 c a S hc ha hpS hbal
    hK a S ha hS4 hSsub hpS hbal
      (h1 c a S hc ha hpS hbal)
      h2res.1
      h2res.2
      (fun p hp hp5 => h3 p (hpS p hp).1 hp5)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R3

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3

/-!
# Coprimality, unitary Euler-product identity, and odd-prime cardinality cap (R1) for Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3.R3.H1

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3.R3.H1` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Adjacent prime-power coprimality `Nat.Coprime (1 + p ^ e) (p ^ e)`.
- `H2`: Euler-product identity `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.
- `H3`: Odd-prime cardinality bound `(n.primeFactors.erase 2).card ≤ n.factorization 2 + 1`.
- `H4`: `Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3.R3.H1` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H1_R1

/-- Adjacent prime-power coprimality `Nat.Coprime (1 + p ^ e) (p ^ e)`. -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Euler-product identity `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Odd-prime cardinality bound `(n.primeFactors.erase 2).card ≤ n.factorization 2 + 1`. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- Open core equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  (
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
        ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
          let b := 2 ^ a * c
          let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
          5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
          (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
          u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
          4 ∣ a →
          ∀ p r : ℕ, p ∈ S → r ∈ S → p < r → p * r ∣ 2 ^ a + 1 →
            (∀ q ∈ S, ¬ p ∣ 1 + q) → (∀ q ∈ S, ¬ r ∣ 1 + q) →
            orderOf (2 : ZMod p) = 2 * a → 2 * a ∣ p - 1 →
            (∀ d < a, ¬ p ∣ 2 ^ d + 1) →
            2 ^ (a.factorization 2 + 1) ∣ r - 1 →
            p ≤ B
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H1_R1

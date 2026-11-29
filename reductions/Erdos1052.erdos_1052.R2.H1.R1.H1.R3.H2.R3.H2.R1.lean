import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3

/-!
# Coprimality, unitary Euler-product identity, and odd-prime cardinality cap (R1) for Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R3.H2

We reduce `Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R3.H2` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Adjacent prime-power coprimality `Nat.Coprime (1 + p ^ e) (p ^ e)`.
- `H2`: Euler-product identity `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.
- `H3`: Odd-prime cardinality bound `(n.primeFactors.erase 2).card ≤ n.factorization 2 + 1`.
- `H4`: `Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R3.H2` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3_H2_R1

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
    by
      classical
      exact
        ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
          let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
          let a := n.factorization 2
          let z := 2^a+1
          let Q := ∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q)
          let U := z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q)
          let L := fun p : ℕ => ∃ r ∈ n.primeFactors.erase 2, p ∣ 1+r^n.factorization r ∧ p ∣ 1+r
          4 ≤ S.card → 0 < a →
          (∀ p ∈ U, ¬ p ∣ a ∧ p^2 ∣ n) →
          (∀ p ∈ U.filter (fun p => ¬ L p), ∃ r ∈ n.primeFactors.erase 2,
            r ≠ p ∧ 2 ≤ n.factorization r ∧ p ∣ 1+r^n.factorization r ∧
            ¬ p ∣ 1+r ∧ 1 < Nat.gcd (n.factorization r) (p-1)) →
          (∏ p ∈ U.filter (fun p => ¬ L p), p) ≤ B
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3_H2_R1

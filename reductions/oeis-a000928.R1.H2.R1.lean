import OMAReductions.R_oeis_a000928_R1

-- Reduction oeis-a000928.R1.H2.R1 of step oeis-a000928.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Denominator-Cleared Reduction of Odd Irregularity Factorial Moments (`oeis-a000928`)

Eliminates `Filter.Tendsto`, `𝓝`, real casts inside the prime sum, and all divisions by
`2 ^ r`, `r.factorial`, and `Nat.primeCounting x` from `OMA.R_oeis_a000928_R1.H2`, reducing the
odd factorial-moment limit `(1 / 2) ^ r / r!` to a pure natural-number bound with `Nat.dist`.
-/

open Filter Topology Finset

namespace OMA.R_oeis_a000928_R1_H2_R1

def H1 : Prop :=
  (∀ r m : ℕ, Odd r → 1 ≤ m → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    m * Nat.dist
      (2 ^ r * r.factorial * ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        (((Finset.Icc 2 (p - 3)).filter fun k =>
          Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card.choose r))
      (Nat.primeCounting x) ≤
    2 ^ r * r.factorial * Nat.primeCounting x) →
  (∀ r : ℕ, Odd r →
    Tendsto (fun x : ℕ =>
      (∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        ((((Finset.Icc 2 (p - 3)).filter fun k =>
          Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card.choose r : ℕ) : ℝ)) /
        (Nat.primeCounting x : ℝ))
      atTop (𝓝 ((1 / 2 : ℝ) ^ r / (r.factorial : ℝ))))

def H2 : Prop :=
  ∀ r m : ℕ, Odd r → 1 ≤ m → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    m * Nat.dist
      (2 ^ r * r.factorial * ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        (((Finset.Icc 2 (p - 3)).filter fun k =>
          Even k ∧ (p : ℤ) ∣ (bernoulli k).num).card.choose r))
      (Nat.primeCounting x) ≤
    2 ^ r * r.factorial * Nat.primeCounting x

theorem main : H1 → H2 → OMA.R_oeis_a000928_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a000928_R1_H2_R1

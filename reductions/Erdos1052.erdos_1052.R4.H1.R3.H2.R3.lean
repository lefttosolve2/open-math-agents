import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3

-- Reduction Erdos1052.erdos_1052.R4.H1.R3.H2.R3 of step Erdos1052.erdos_1052.R4.H1.R3.H2
-- Credit: @tsik2011-dev

/-!
Additive Lifting-the-Exponent Decomposition of the 3-Adic Valuation

Splits the uniform bound `padicValNat 3 n ≤ E` on unitary perfect numbers into:
1. `H1`: Unconditional additive 3-adic LTE conservation decomposing `padicValNat 3 n`
   over `T = {p ∈ n.primeFactors | p % 3 = 2 ∧ Odd (n.factorization p)}` into the
   first-order base-successor sum `∑ p ∈ T, padicValNat 3 (p + 1)` and the higher-order
   exponent-lift sum `∑ p ∈ T, padicValNat 3 (n.factorization p)`.
2. `H2`: Uniform bound on the aggregate first-order base-successor 3-adic supply.
3. `H3`: Uniform bound on the aggregate higher-order exponent-lift 3-adic supply
   (which vanishes identically on all simple primes and all exponents coprime to 3).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R3

open scoped BigOperators

/-- Unconditional additive 3-adic LTE decomposition of `padicValNat 3 n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let T := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    padicValNat 3 n =
      (∑ p ∈ T, padicValNat 3 (p + 1)) + (∑ p ∈ T, padicValNat 3 (n.factorization p))

/-- Uniform bound on aggregate first-order base-successor 3-adic supply. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ p ∈ n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p)),
      padicValNat 3 (p + 1) ≤ A

/-- Uniform bound on aggregate higher-order exponent-lift 3-adic supply. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ p ∈ n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p)),
      padicValNat 3 (n.factorization p) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3.H2 := by
  intro h1 h2 h3
  obtain ⟨A, hA⟩ := h2
  obtain ⟨B, hB⟩ := h3
  refine ⟨A + B, fun n hn => ?_⟩
  have hsum := h1 n hn
  have h1' := hA n hn
  have h2' := hB n hn
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R3

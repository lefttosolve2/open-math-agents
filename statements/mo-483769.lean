import Mathlib

/-!
# The power of the counting function for the ratio of prime-factor counts

Source: https://mathoverflow.net/questions/483769

The linked precursor, https://mathoverflow.net/questions/483757, specifies that the
powerful and squarefree parts are coprime. The conclusion specifies the exact
power of growth, (x^{3/4+o(1)}), for every fixed positive threshold.
-/

namespace OMA.S_mo_483769

/-- Every prime in the factorization of a powerful integer has exponent at least two. -/
def Powerful (s : ℕ) : Prop :=
  ∀ p ∈ s.primeFactors, 2 ≤ s.factorization p

/-- The two prime-factor counts, with and without multiplicities, satisfy the strict ratio test. -/
def Qualifies (ε : ℝ) (n : ℕ) : Prop :=
  (1 + ε) * (n.primeFactors.card : ℝ) < (n.primeFactorsList.length : ℝ) ∧
    ∃ s q : ℕ, n = s * q ∧ s.Coprime q ∧ Powerful s ∧ Squarefree q ∧ 1 < q ∧ q < s

noncomputable def count (ε x : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 1 ⌊x⌋₊).filter (Qualifies ε)).card

/-- The counting function has growth exponent three quarters for each fixed positive threshold. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in Filter.atTop,
      x ^ ((3 : ℝ) / 4 - δ) ≤ (count ε x : ℝ) ∧
        (count ε x : ℝ) ≤ x ^ ((3 : ℝ) / 4 + δ) := by
  sorry

end OMA.S_mo_483769

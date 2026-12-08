import Mathlib

/-!
# Mahler's theorem in the primes

Source: https://mathoverflow.net/questions/235682
Credit: @King-ty

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_235682

/-- Evaluation of an integral binary form at an integral point, viewed as a real number. -/
noncomputable def evalReal (F : MvPolynomial (Fin 2) ℤ) (v : Fin 2 → ℤ) : ℝ :=
  MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => (v i : ℝ)) F

/-- The planar area of the unit sublevel set of a binary form. -/
noncomputable def unitArea (F : MvPolynomial (Fin 2) ℤ) : ℝ :=
  (MeasureTheory.volume
    {v : Fin 2 → ℝ |
      |MvPolynomial.eval₂ (Int.castRingHom ℝ) v F| ≤ 1}).toReal

/-- A nonzero integer whose absolute value is prime, including both signs. -/
def IsSignedPrime (z : ℤ) : Prop :=
  z.natAbs.Prime

/-- The number of ordered pairs of signed primes at which `|F|` is at most `Z`. -/
noncomputable def primeValueCount (F : MvPolynomial (Fin 2) ℤ) (Z : ℝ) : ℕ :=
  {v : Fin 2 → ℤ | IsSignedPrime (v 0) ∧ IsSignedPrime (v 1) ∧
    |evalReal F v| ≤ Z}.ncard

/-- Mahler's asymptotic formula for values of a binary form at pairs of primes. -/
theorem main :
    ∀ (F : MvPolynomial (Fin 2) ℤ) (d : ℕ),
      F.IsHomogeneous d → Irreducible F → 3 ≤ d →
      ∃ (μ : ℕ → ℝ) (C : ℝ),
        Filter.Tendsto
          (fun N : ℕ =>
            ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, μ p)
          Filter.atTop (nhds C) ∧
        Filter.Tendsto
          (fun Z : ℝ =>
            (primeValueCount F Z : ℝ) /
              (unitArea F * C * (d : ℝ) ^ 2 * Z ^ (2 / (d : ℝ)) /
                (Real.log Z) ^ 2))
          Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_235682


import Mathlib

/-!
# A185095: Rectangular array read by antidiagonals: row q has generating function Fq(x) = sum{r=0,...,q-1} ((q-r)*(-1)^r*binomial(2*q-r,r)*x^

Source: https://oeis.org/A185095
Credit: @King-ty

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a185095

/-- The numerator of the generating function for row `q`. -/
noncomputable def rowNumerator (q : ℕ) : Polynomial ℚ :=
  ∑ r ∈ Finset.range q,
    Polynomial.C (((q - r : ℕ) : ℚ) * (-1 : ℚ) ^ r *
      (Nat.choose (2 * q - r) r : ℚ)) * Polynomial.X ^ r

/-- The denominator of the generating function for row `q`. -/
noncomputable def rowDenominator (q : ℕ) : Polynomial ℚ :=
  ∑ s ∈ Finset.range (q + 1),
    Polynomial.C ((-1 : ℚ) ^ s * (Nat.choose (2 * q - s) s : ℚ)) *
      Polynomial.X ^ s

/-- The rational generating function `F_q` from A185095. -/
noncomputable def rowGeneratingFunction (q : ℕ) : PowerSeries ℚ :=
  (rowNumerator q : PowerSeries ℚ) * (rowDenominator q : PowerSeries ℚ)⁻¹

/-- The entry in row `q` and column `n` of the rectangular array. -/
noncomputable def entry (q n : ℕ) : ℚ :=
  PowerSeries.coeff n (rowGeneratingFunction q)

/-- The ordinary generating function of column `n`, indexed by `q = 0, 1, ...`. -/
noncomputable def columnGeneratingFunction (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun q => entry q n)

/-- The cosine formula for the entries and the rational form of every column generating function. -/
theorem main :
    (∀ q : ℕ, 1 ≤ q → ∀ n : ℕ,
      (entry q n : ℝ) = (2 : ℝ) ^ (2 * n) *
        ∑ j ∈ Finset.Icc 1 (n + 1),
          (Real.cos ((j : ℝ) * Real.pi / (2 * (q : ℝ) + 1))) ^ (2 * n)) ∧
    (∀ n : ℕ, ∃ H : Polynomial ℚ,
      columnGeneratingFunction n =
        (H : PowerSeries ℚ) * ((1 - PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹) := by
  sorry

end OMA.S_oeis_a185095


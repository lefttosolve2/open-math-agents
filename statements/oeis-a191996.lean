import Mathlib

/-!
# A191996: Numerators of partial products of a Hardy-Littlewood constant.

Source: https://oeis.org/A191996
Credit: @snhrdt

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

The rational partial products are r(n) = 2 * product_{j=2..n} (1 - 1/(p(j)-1)^2), with p(j) the
j-th prime (OEIS indexing p(1) = 2), and a(n) is the numerator of r(n), offset 1. The source gives
the first 19 terms and states that r(n) tends to the constant 1.3203236... (A114907), the
Hardy-Littlewood constant for the polynomials x and x + 2 (twin primes), citing Conrad, Example 1.
-/

namespace OMA.S_oeis_a191996

/-- The `j`th prime, with the OEIS indexing `p(1) = 2`. -/
noncomputable def primeNth (j : ℕ) : ℕ :=
  Nat.nth Nat.Prime (j - 1)

/-- The rational partial product `r(n) = 2 * product_{j=2..n} (1 - 1/(p(j)-1)^2)`, in exact arithmetic. -/
noncomputable def partialProduct (n : ℕ) : ℚ :=
  2 * ∏ j ∈ Finset.Icc 2 n, (1 - (1 / ((primeNth j : ℚ) - 1)) ^ 2)

/-- A191996(n): the numerator of the reduced rational `r(n)`. -/
noncomputable def seqA (n : ℕ) : ℤ :=
  (partialProduct n).num

/-- The limiting Hardy-Littlewood constant `2 * product_{p > 2} (1 - 1/(p-1)^2)`. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : Nat.Primes,
    if (p : ℕ) = 2 then 1
    else 1 - (1 / (((p : ℕ) : ℝ) - 1)) ^ 2

/-- The source's data (first 19 terms) and its assertion that `r(n)` tends to the constant. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → n ≤ 19 →
      seqA n = ([2, 3, 45, 175, 693, 11011, 2807805, 302307005, 402243205, 714186915,
        42803602439, 11086133031701, 5908908905896633, 1488200914442251997,
        3041106216468949733, 16213234917387714257, 21611220383343195817,
        77778782159652161745383, 67745319261057032880228593] : List ℤ).getD (n - 1) 0) ∧
    Filter.Tendsto (fun n : ℕ => (partialProduct n : ℝ)) Filter.atTop (nhds twinPrimeConstant) := by
  sorry

end OMA.S_oeis_a191996

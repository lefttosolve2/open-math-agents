import Mathlib

/-!
# Expressions of $tanh$ type whose continued fractions have two shifts per period

Source: https://mathoverflow.net/questions/121355
Credit: @para1lel

The final denominator-divisibility conjecture in the question. In a Hurwitzian
expansion of the given tanh expression, the denominators of the rational numbers
represented by the fixed blocks divide the least common multiple of `q` and the
denominators of `s` and `t`.
-/

namespace OMA.S_mo_121355

/-- The finite continued fraction `[0; digits]`. -/
private def continuedFraction (digits : List ℤ) : ℚ :=
  let fraction : GenContFract ℚ :=
    ⟨0, Stream'.Seq.ofList (digits.map fun digit => ⟨1, (digit : ℚ)⟩)⟩
  fraction.convs digits.length

/-- The digits in the `j`-th repetition of fixed blocks and affine shifts.
A triple `(v, a, b)` contributes the fixed block `v` followed by `a * j + b`. -/
private def periodDigits (period : List (List ℕ × ℕ × ℤ)) (j : ℕ) : List ℤ :=
  period.flatMap fun (block, slope, intercept) =>
    block.map Int.ofNat ++ [(slope : ℤ) * (j : ℤ) + intercept]

open Filter in
open scoped Topology in
theorem main :
    ∀ (p q : ℕ), 0 < p → p < q → p.Coprime q →
    ∀ (s t : ℚ), 0 < s → 0 < t →
    (∃ m : ℕ, (q : ℚ) ^ 2 * s * t = m) →
    ∀ (period : List (List ℕ × ℕ × ℤ)), period ≠ [] →
    (∀ block ∈ period, ∀ d ∈ block.1, 0 < d) →
    (∀ block ∈ period,
      0 < block.2.1 ∧ -1 ≤ block.2.2 ∧ 0 < (block.2.1 : ℤ) + block.2.2) →
    Tendsto
      (fun n : ℕ => (continuedFraction ((List.range n).flatMap (periodDigits period)) : ℝ))
      atTop (𝓝 ((p : ℝ) / q + (1 / (q : ℝ)) * Real.sqrt ((t : ℝ) / s) *
        Real.tanh (1 / ((q : ℝ) * Real.sqrt ((s : ℝ) * t))))) →
    ∀ block ∈ period, (continuedFraction (block.1.map Int.ofNat)).den ∣
      Nat.lcm q (Nat.lcm s.den t.den) := by
  sorry

end OMA.S_mo_121355


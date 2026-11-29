import Mathlib

/-!
# Sums of even powers of tangents at equally spaced angles

Source: https://mathoverflow.net/questions/50339
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question asks whether the following identities, "valid for `m ∈ ℕ`", are known:
`∑_{k=1}^m tan²(π(2k-1)/(4m)) = m(2m-1)`,
`∑_{k=1}^m tan²(πk/(2m+1)) = m(2m+1)`, and
`∑_{k=1}^m tan⁴(π(2k-1)/(4m)) = (1/3) m(2m-1)(4m²+2m-3)`.

`main` states all three identities, each for every natural number `m` (including `m = 0`, where
both sides are `0`; the angle `π(2k-1)/(4m)` is never evaluated there, since the sum is empty).
Angles are in radians, `Real.tan` is the real tangent, and `k` ranges over `1, …, m`.
These are the three displayed identities of the question; the proof (in `proof.lean`) is by
Vieta's formulas applied to the polynomials `Re (1 + i t)^n` and `Im (1 + i t)^n / t` in `t²`,
whose roots are exactly the numbers `tan²` appearing in the sums.
-/

namespace OMA.S_mo_50339

theorem main :
    (∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m,
        Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ^ 2 = (m : ℝ) * (2 * (m : ℝ) - 1)) ∧
    (∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m,
        Real.tan (Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)) ^ 2 = (m : ℝ) * (2 * (m : ℝ) + 1)) ∧
    (∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m,
        Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ^ 4 =
          (1 / 3) * (m : ℝ) * (2 * (m : ℝ) - 1) * (4 * (m : ℝ) ^ 2 + 2 * (m : ℝ) - 3)) := by
  sorry

end OMA.S_mo_50339

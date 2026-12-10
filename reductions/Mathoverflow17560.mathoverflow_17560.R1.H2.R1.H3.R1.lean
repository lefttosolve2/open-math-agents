import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1
import Mathlib

/-!
# Step `Mathoverflow17560…H2.R1.H3.R1`: split the index pair by the first component

`H3` of that reduction asserts that when both `2^x` and `3^x` are natural numbers, **no** entry of the exponential matrix
`exp (uᵢ · vⱼ)` (with `u = ![1, x]` and `v = ![log 2, log 3]`) is transcendental over `ℚ`:

    ∀ x : ℝ, (∃ m, (2:ℝ)^x = m) → (∃ m, (3:ℝ)^x = m) →
      ∀ i j : Fin 2, ¬ Transcendental ℚ (exp (uᵢ · vⱼ))

The split is by the **first index** `i ∈ Fin 2`:

* `H1` — `i = 0`, so `u₀ = 1` and the four values reduce to `exp (vⱼ) = 2` or `3`, both rational: the pair `(j = 0)` and
  `(j = 1)` are handled inside this branch.
* `H2` — `i = 1`, so `u₁ = x` and the values are `exp (x · log 2) = 2^x` and `exp (x · log 3) = 3^x`, which are natural
  numbers by the hypotheses — using the existence assumptions, which the `i = 0` branch does not need at all.

The contrast is the point of the split: the `i = 0` row is transcendental-free for trivial reasons (`exp 0`-type
specialisation to rationals), whereas the `i = 1` row requires both existence hypotheses. So the two branches use
genuinely different parts of the hypothesis set.

Both branches are inhabited (each `i ∈ Fin 2` occurs), so no empty branch. The conclusion is a `∀` over indices, so
`main` combines the two branches by case analysis on `i` rather than choosing a witness.

**Rules checked before writing:** parent declares `namespace OMA.R_Mathoverflow17560_…_R1_H2_R1` (round 619); no `open`
line to repeat (round 621 — verified); both branches inhabited (round 506/620).

Third and final hypothesis of the family opened at round 634 — the run completes at 634 (42 s) + 635 (18 s) + 636
(≈18 s) ≈ 78 s for three reductions.
-/

-- Reduction Mathoverflow17560.mathoverflow_17560.R1.H2.R1.H3.R1 of step
-- Mathoverflow17560.mathoverflow_17560.R1.H2.R1.H3
-- Credit: @thread3d

namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1_H3_R1

/-- The row `i = 0`, where `u₀ = 1` and only rational exponentials occur. -/
def H1 : Prop :=
  ∀ x : ℝ, (∃ m : ℕ, (2 : ℝ) ^ x = m) → (∃ m : ℕ, (3 : ℝ) ^ x = m) →
    ∀ j : Fin 2,
      ¬ Transcendental ℚ (Complex.exp (((![1, (x : ℂ)] : Fin 2 → ℂ) 0) *
        ((![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] : Fin 2 → ℂ) j)))

/-- The row `i = 1`, where `u₁ = x` and both existence hypotheses are used. -/
def H2 : Prop :=
  ∀ x : ℝ, (∃ m : ℕ, (2 : ℝ) ^ x = m) → (∃ m : ℕ, (3 : ℝ) ^ x = m) →
    ∀ j : Fin 2,
      ¬ Transcendental ℚ (Complex.exp (((![1, (x : ℂ)] : Fin 2 → ℂ) 1) *
        ((![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] : Fin 2 → ℂ) j)))

theorem main : H1 → H2 → OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1.H3 := by
  intro h1 h2 x h2x h3x i
  fin_cases i
  · exact h1 x h2x h3x
  · exact h2 x h2x h3x

end OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1_H3_R1

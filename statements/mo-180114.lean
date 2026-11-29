import Mathlib

/-!
# Separability of the space of stopped paths

Source: https://mathoverflow.net/questions/180114
Credit: @marcusbuffett

Question (MathOverflow 180114, 2014). Let `𝒞(ℝ₊)` be the space of continuous functions
`f : [0, ∞) → ℝ` with `f(0) = 0`, and let `Ω = ℝ₊ × 𝒞(ℝ₊)` carry the distance
`d((t, f), (t', f')) = |t - t'| + ‖f_t - f'_{t'}‖`, where `‖·‖` is the uniform norm
`‖g‖ = sup_{u ≥ 0} |g(u)|` and `g_t(u) = g(min(t, u))` is the path stopped at time `t`.
Is `Ω` separable for `d`? (As noted on the question, `d` is only a pseudometric.)

`main` states the positive answer: there is a countable set `S ⊆ Ω` such that every point of
`Ω` is within any `ε > 0` of some point of `S`.

Conventions:
* `ℝ₊` is `ℝ≥0`, and `𝒞(ℝ₊)` is `{f : C(ℝ≥0, ℝ) // f 0 = 0}`.
* The supremum is the real `⨆ u : ℝ≥0`. The family `u ↦ |f (min t u) - f' (min t' u)|` is
  always bounded (stopped paths are bounded), so this is the true supremum.
-/

open NNReal

namespace OMA.S_mo_180114

/-- The space `ℝ₊ × 𝒞(ℝ₊)`. -/
abbrev Ω := ℝ≥0 × {f : C(ℝ≥0, ℝ) // f 0 = 0}

/-- The distance `d((t, f), (t', f')) = |t - t'| + sup_u |f(min(t, u)) - f'(min(t', u))|`. -/
noncomputable def d (a b : Ω) : ℝ :=
  |(a.1 : ℝ) - b.1| + ⨆ u : ℝ≥0, |a.2.1 (min a.1 u) - b.2.1 (min b.1 u)|

/-- `Ω` is separable for `d`: some countable subset is `d`-dense. -/
theorem main : ∃ S : Set Ω, S.Countable ∧ ∀ ω : Ω, ∀ ε > 0, ∃ s ∈ S, d ω s < ε := by
  sorry

end OMA.S_mo_180114

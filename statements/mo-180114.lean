import Mathlib

/-!
# Separability of R_+ x C(R_+)

Source: https://mathoverflow.net/questions/180114
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

Question: let `C(R_+)` be the continuous functions `f : [0,∞) → ℝ` with `f 0 = 0`, let
`Ω = R_+ × C(R_+)`, and for `(t,f), (t',f')` put
`d((t,f),(t',f')) = |t - t'| + ‖f_t - f'_{t'}‖` where `‖·‖` is the supremum norm over `u ≥ 0` and
`g_t(u) = g(min(t,u))`. "Is `Ω` separable for the distance `d`?"

`main` formalises exactly that: there is a countable set `D ⊆ Ω` such that every point of `Ω`
is within `d`-distance `< ε` of a point of `D`, for every `ε > 0`. Conventions: `R_+` is
`NNReal`; the supremum is the real `iSup` over `u : NNReal` (the family is bounded, so this
is the true supremum). `d` is only a pseudo-metric (as the question notes), so separability is
stated through density with respect to `d`.
The answer shows it is true (rational pairs with piecewise linear functions).
-/

namespace OMA.S_mo_180114

/-- The distance `d((t,f),(t',f')) = |t - t'| + sup_u |f(min t u) - f'(min t' u)|`. -/
noncomputable def d (x y : NNReal × C(NNReal, ℝ)) : ℝ :=
  |(x.1 : ℝ) - (y.1 : ℝ)| + ⨆ u : NNReal, |x.2 (min x.1 u) - y.2 (min y.1 u)|

theorem main : ∃ D : Set (NNReal × C(NNReal, ℝ)), D.Countable ∧ (∀ p ∈ D, p.2 0 = 0) ∧
    ∀ x : NNReal × C(NNReal, ℝ), x.2 0 = 0 → ∀ ε : ℝ, 0 < ε → ∃ y ∈ D, d x y < ε := by
  sorry

end OMA.S_mo_180114

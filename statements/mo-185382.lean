import Mathlib

/-!
# A negative answer to a Neumann-type inequality near a positive function
Source: https://mathoverflow.net/questions/185382

The asker fixes a positive function `Phi` satisfying the Neumann condition on a bounded smooth
domain and asks whether `f(u) = int u * (Lap Phi)/Phi + Phi * (Lap u)/u` is nonnegative for all
`u` in a small `C^1` ball around `Phi` (inside the Neumann class `S`).

Answer (the domain here is the interval `(0,1)`, a bounded domain with smooth boundary in
dimension one): the answer is no for every non constant `Phi`. For every such `Phi` and every
`delta > 0` there is a positive `u` in `S` with `|u - Phi| < delta` and `|u' - Phi'| < delta` on
`[0,1]` (so `u` lies in the `C^1` ball) and `f(u) < 0`.  (If `Phi` is constant the inequality does
hold, so non constancy is exactly the needed hypothesis.)  The witness is `u = Phi * exp (s * Phi)`
with small `s > 0`.
-/

namespace OMA.S_mo_185382

theorem main :
    ∀ Φ : ℝ → ℝ, ContDiff ℝ 2 Φ → deriv Φ 0 = 0 → deriv Φ 1 = 0 →
      (∀ x ∈ Set.Icc (0:ℝ) 1, 0 < Φ x) → (∃ x ∈ Set.Icc (0:ℝ) 1, deriv Φ x ≠ 0) →
      ∀ δ : ℝ, 0 < δ → ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ deriv u 0 = 0 ∧ deriv u 1 = 0 ∧
        (∀ x ∈ Set.Icc (0:ℝ) 1, 0 < u x) ∧
        (∀ x ∈ Set.Icc (0:ℝ) 1, |u x - Φ x| < δ ∧ |deriv u x - deriv Φ x| < δ) ∧
        ∫ x in (0:ℝ)..1, (u x * (deriv (deriv Φ) x / Φ x) + Φ x * (deriv (deriv u) x / u x)) < 0 := by
  sorry

end OMA.S_mo_185382

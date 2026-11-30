import Mathlib

/-!
# Saturation of the response to P

MathOverflow question 273258 and Amir Sagiv's answer 273261.
https://mathoverflow.net/questions/273258#273261

At fixed X, the term s X P / (k + P) saturates at s X as P increases
without bound. This gives a bound and a limit for the response of the
right-hand side of the X equation to P.
-/

namespace OMA.S_mo_273258

open Filter
open scoped Topology

theorem main :
    ∀ (a s X k d : ℝ), 0 ≤ s → 0 ≤ X → 0 < k →
      Tendsto (fun P : ℝ => s * X * (P / (k + P))) atTop (𝓝 (s * X)) ∧
      Tendsto (fun P : ℝ => a + s * X * (P / (k + P)) - d * X)
        atTop (𝓝 (a + s * X - d * X)) ∧
      ∀ P : ℝ, 0 ≤ P →
        a + s * X * (P / (k + P)) - d * X ∈ Set.Icc (a - d * X) (a + s * X - d * X) := by
  sorry

end OMA.S_mo_273258

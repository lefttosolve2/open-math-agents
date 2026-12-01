import Mathlib
/-! # Failure of the boundary singular-kernel limit
Source: https://mathoverflow.net/questions/337264

On the bounded smooth one-dimensional domain (0,1), at its boundary point 0,
the admissible function sin has no finite Lebesgue integral in the proposed
formula for any 1/2 ≤ s < 1. Thus the proposed limit need not be defined.
-/
namespace OMA.S_mo_337264
 theorem main :
    ContDiff ℝ 2 Real.sin ∧
    (∀ x : ℝ, |Real.sin x| ≤ 1 ∧ |deriv Real.sin x| ≤ 1 ∧
      |deriv (deriv Real.sin) x| ≤ 1) ∧
    (0 : ℝ) ∈ frontier (Set.Ioo (0 : ℝ) 1) ∧
    ∀ s : ℝ, 1 / 2 ≤ s → s < 1 →
      ¬ MeasureTheory.IntegrableOn
        (fun y : ℝ => (Real.sin 0 - Real.sin y) / |0 - y| ^ (1 + 2 * s))
        (Set.Ioo 0 1) := by sorry
end OMA.S_mo_337264

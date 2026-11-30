import Mathlib

/-!
# Multiple integral with diagonal constraint (short-range)

Source: https://mathoverflow.net/questions/426874
Credit: @marcusbuffett
-/

namespace OMA.S_mo_426874

open scoped BigOperators

open MeasureTheory
open scoped ENNReal

/-- The proposed bound cannot hold uniformly in the dimension, even at any
one fixed exponent between zero and one. A positive-volume box of
configurations with a close neighbor for every coordinate can have volume
independent of the number of additional coordinates. -/
theorem main : ∀ b : ℝ, 0 < b → b < 1 →
    ¬ ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (δ ε : ℝ), 0 < ε → ε < δ → δ < 1 →
        let S := {a : I → ℝ | (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) ∧
          ∀ i, ∃ j, j ≠ i ∧ |a i - a j| < δ}
        (∫⁻ a in S, ENNReal.ofReal
          (∏ i : I, ∏ j ∈ Finset.univ.filter (· ≠ i),
            (δ / min (max ε |a i - a j|) δ) ^ b)) ≤
          ENNReal.ofReal (C ^ Fintype.card I * δ ^ (k * (Fintype.card I : ℝ))) := by sorry

end OMA.S_mo_426874

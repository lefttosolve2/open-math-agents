import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
Source: https://mathoverflow.net/questions/81223
The author's comment adds the nested-simplex application. The primary
variables sum to one, and each secondary block sums to its primary
variable. With positive block sizes m, the exact minimizer of the sum
of u log u over both levels gives primary weights proportional to
sqrt(m) and splits each weight uniformly across the secondary block.
The formula can be evaluated with a pass over block sizes followed by
one pass to write the entries.
-/
namespace OMA.S_mo_81223

open scoped BigOperators

noncomputable def entropyTerm (u : ℝ) : ℝ := u * Real.log u

noncomputable def total {I : Type*} [Fintype I] (m : I → ℕ) : ℝ :=
  ∑ i, Real.sqrt (m i : ℝ)

noncomputable def primary {I : Type*} [Fintype I] (m : I → ℕ) (i : I) : ℝ :=
  Real.sqrt (m i : ℝ) / total m

noncomputable def secondary {I : Type*} [Fintype I] (m : I → ℕ) (i : I)
    (_ : Fin (m i)) : ℝ :=
  primary m i / (m i : ℝ)

def Feasible {I : Type*} [Fintype I] (m : I → ℕ)
    (x : I → ℝ) (y : ∀ i, Fin (m i) → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ (∀ i j, 0 < y i j) ∧
  (∑ i, x i) = 1 ∧ ∀ i, (∑ j, y i j) = x i

noncomputable def objective {I : Type*} [Fintype I] {m : I → ℕ}
    (x : I → ℝ) (y : ∀ i, Fin (m i) → ℝ) : ℝ :=
  ∑ i, (entropyTerm (x i) + ∑ j, entropyTerm (y i j))

theorem main :
    ∀ {I : Type*} [Fintype I] [Nonempty I] (m : I → ℕ), (∀ i, 0 < m i) →
      Feasible m (primary m) (secondary m) ∧
      ∀ x y, Feasible m x y →
        objective (primary m) (secondary m) ≤ objective x y ∧
          (objective x y = objective (primary m) (secondary m) ↔
            x = primary m ∧ y = secondary m) := by
  sorry

end OMA.S_mo_81223

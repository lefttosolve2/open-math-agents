import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The open-box quadratic program has infimum zero in dimension at least three

Source: https://mathoverflow.net/questions/221238

The last coordinate is the objective and must lie in `(0,2)`. Each fixed
row excludes an open Euclidean ball of radius two. With at least two
horizontal coordinates, each center strictly inside the box is at
squared horizontal distance at most four from at most one corner.
A corner outside all closed balls can be perturbed inside the box.
Its horizontal coordinates then work for every objective value in `(0,2)`.

The first result allows any number of fixed rows smaller than the number
of horizontal corners. The result for the source's number of rows gives
the exact projected feasible set and its infimum. Another clause keeps
the optional zero row and row `(2,0,…,0)`. The final clauses give exact
small-dimensional feasibility criteria, including a dimension-two
instance with strictly positive infimum.
-/

namespace OMA.S_mo_221238

open Finset
open scoped BigOperators

/-- The horizontal contribution to a squared distance. -/
def horizontalSq {ι : Type} [Fintype ι] (x a : ι → ℝ) : ℝ :=
  ∑ j, (x j-a j)^2

/-- The constraints after splitting off the last coordinate. -/
def feasible {ι κ : Type} [Fintype ι] (a : κ → ι → ℝ) (b : κ → ℝ)
    (x : ι → ℝ) (t : ℝ) : Prop :=
  (∀ j, |x j| < 2) ∧ 0 < t ∧ t < 2 ∧
    ∀ i, 4 ≤ horizontalSq x (a i)+(t-b i)^2

/-- At the fixed objective value, the forbidden horizontal interval has this radius. -/
noncomputable def sliceRadius (t b : ℝ) : ℝ :=
  Real.sqrt (max 0 (4-(t-b)^2))

theorem main :
    (∀ (m k : ℕ), 2 ≤ m → k < 2^m → ∀ (a : Fin k → Fin m → ℝ)
      (b : Fin k → ℝ), (∀ i j, |a i j| < 2) →
      ∃ x : Fin m → ℝ, ∀ t : ℝ, 0 < t → t < 2 → feasible a b x t) ∧
    (∀ (m : ℕ), 2 ≤ m → ∀ (a : Fin (m+1) → Fin m → ℝ) (b : Fin (m+1) → ℝ),
      (∀ i j, |a i j| < 2) →
      {t : ℝ | ∃ x, feasible a b x t} = Set.Ioo 0 2 ∧
      IsGLB {t : ℝ | ∃ x, feasible a b x t} 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (a : Fin n → Option (Fin n) → ℝ) (b : Fin n → ℝ),
      (∀ i j, |a i j| < 2) → ∃ x : Option (Fin n) → ℝ,
      ∀ t : ℝ, 0 < t → t < 2 → feasible a b x t ∧
        4 ≤ horizontalSq x (fun _ => 0)+t^2 ∧
        4 ≤ horizontalSq x (fun j => if j = none then 2 else 0)+t^2) ∧
    (∀ z t : ℝ, |z| < 2 → 0 < t → t < 2 → (4 ≤ (t-z)^2 ↔ z+2 ≤ t)) ∧
    (∀ a₀ b₀ a₁ b₁ t : ℝ,
      let l₀ := a₀-sliceRadius t b₀
      let r₀ := a₀+sliceRadius t b₀
      let l₁ := a₁-sliceRadius t b₁
      let r₁ := a₁+sliceRadius t b₁
      (∃ x : ℝ, |x| < 2 ∧ 4 ≤ (x-a₀)^2+(t-b₀)^2 ∧ 4 ≤ (x-a₁)^2+(t-b₁)^2) ↔
      (-2 < min l₀ l₁) ∨ (r₀ ≤ l₁ ∧ r₀ < 2 ∧ -2 < l₁) ∨
        (r₁ ≤ l₀ ∧ r₁ < 2 ∧ -2 < l₀) ∨ (max r₀ r₁ < 2)) ∧
    (∀ t : ℝ, 0 < t → t < 2 →
      ((∃ x : ℝ, |x| < 2 ∧ 4 ≤ (x+(1/2:ℝ))^2+t^2 ∧ 4 ≤ (x-(1/2:ℝ))^2+t^2)
        ↔ Real.sqrt 7/2 < t)) := by
  sorry

end OMA.S_mo_221238

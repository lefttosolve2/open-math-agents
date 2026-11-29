import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Basic

/-!
# Two completely different norms on a unital algebra!

Source: https://mathoverflow.net/questions/418736

Does there exist a unital normed algebra `(A, ‖·‖)` over `ℂ` carrying another norm `‖·‖₁` such
that `(A, ‖·‖₁)` is also a unital normed algebra with the same unit, and such that every element
of the intersection `{x : ‖x - 1‖ < 1} ∩ {x : ‖x - 1‖₁ < 1}` has the form `α • 1` with `α ∈ ℂ`,
`0 < |α| ≤ 1`?

A unital normed algebra norm is a norm that is submultiplicative and takes the value `1` at the
unit. The statement below says that no such algebra and pair of norms exists.
-/

namespace OMA.S_mo_418736

/-- `n` is a unital algebra norm on the complex algebra `A`. -/
def IsUnitalAlgNorm {A : Type*} [Ring A] [Algebra ℂ A] (n : A → ℝ) : Prop :=
  (∀ x, n x = 0 ↔ x = 0) ∧
  (∀ x y, n (x + y) ≤ n x + n y) ∧
  (∀ (c : ℂ) x, n (c • x) = ‖c‖ * n x) ∧
  (∀ x y, n (x * y) ≤ n x * n y) ∧
  n 1 = 1

theorem main :
    ∀ (A : Type) [Ring A] [Algebra ℂ A] (n₁ n₂ : A → ℝ),
      IsUnitalAlgNorm n₁ → IsUnitalAlgNorm n₂ →
        ¬ (∀ x : A, n₁ (x - 1) < 1 → n₂ (x - 1) < 1 →
            ∃ α : ℂ, x = α • (1 : A) ∧ 0 < ‖α‖ ∧ ‖α‖ ≤ 1) := by
  sorry

end OMA.S_mo_418736

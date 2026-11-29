import Mathlib

/-!
# A generalization of extremal disconnectedness

Source: https://mathoverflow.net/questions/490911
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

For `n ≥ 2` the property `P n X` says: for all open sets `U_1, ..., U_n` of `X`,
`cl (⋂ᵢ Uᵢ) ⊇ ⋂ᵢ cl (⋂_{j ≠ i} Uⱼ)`.  The question observes `P n → P (n+1)` and asks whether
the properties are really distinct, e.g. whether some space satisfies `P 3` without `P 2`.
`main` formalises the general form: for every `n ≥ 2` there is a topological space satisfying
`P (n+1)` but not `P n`. No separation axiom is imposed (the Hausdorff variant is not covered).
-/

namespace OMA.S_mo_490911

/-- The property `(P_n)` of the question, indexed by `Fin n`. -/
def P (n : ℕ) (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : Fin n → Set X, (∀ i, IsOpen (U i)) →
    (⋂ i, closure (⋂ j, ⋂ (_ : j ≠ i), U j)) ⊆ closure (⋂ i, U i)

theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ (X : Type) (_ : TopologicalSpace X), P (n + 1) X ∧ ¬ P n X := by sorry

end OMA.S_mo_490911

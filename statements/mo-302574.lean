import Mathlib

/-!
# A basis-exchange-type condition versus matroid quotients

Source: https://mathoverflow.net/questions/302574

Question (MathOverflow 302574). Let `M` and `N` be matroids on a finite set `E`. Consider the
condition: whenever `X ⊆ Y ⊆ E`, `X` is independent in `N` and `Y` is spanning in `M`, then `X`
is independent in `M` and `Y` is spanning in `N`. This holds when `N` is a quotient of `M`.
Is the condition equivalent to `N` being a quotient of `M`?

An answer on the thread shows that it is not. On `E = {A, B, C}` let `N` have bases `{A}` and
`{B}` and let `M` have bases `{A, B}` and `{A, C}`. The pair satisfies the condition, but `{B, C}`
is a circuit of `M` that is not a union of circuits of `N`.

Conventions: matroids are Mathlib's `Matroid α` with ground set `Set.univ` on a finite type `α`.
`N` is a quotient of `M` when every circuit of `M` is a union of circuits of `N`, that is, every
element of a circuit `C` of `M` lies in a circuit of `N` contained in `C`.
-/

namespace OMA.S_mo_302574

/-- The condition of the question. -/
def Condition {α : Type} (M N : Matroid α) : Prop :=
  ∀ X Y : Set α, X ⊆ Y → N.Indep X → M.Spanning Y → M.Indep X ∧ N.Spanning Y

/-- `N` is a quotient of `M`: every circuit of `M` is a union of circuits of `N`. -/
def IsQuotient {α : Type} (N M : Matroid α) : Prop :=
  ∀ C : Set α, M.IsCircuit C → ∀ e ∈ C, ∃ C' : Set α, N.IsCircuit C' ∧ e ∈ C' ∧ C' ⊆ C

/-- The condition does not imply that `N` is a quotient of `M`. -/
theorem main :
    ¬ ∀ (α : Type) [Finite α] (M N : Matroid α), M.E = Set.univ → N.E = Set.univ →
      Condition M N → IsQuotient N M := by
  sorry

end OMA.S_mo_302574

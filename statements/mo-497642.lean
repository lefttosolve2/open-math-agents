import Mathlib

open Prod.Lex

namespace OMA.S_mo_497642

/-- There is a densely ordered abelian group with a monotone quotient onto
the rationals and convex kernel, which is not order-isomorphic as a group to
the lexicographic product of the quotient and kernel. -/
theorem main :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : LinearOrder A)
      (_ : IsOrderedAddMonoid A) (_ : DenselyOrdered A) (q : A →+ ℚ),
      Monotone q ∧ Function.Surjective q ∧ Set.OrdConnected (q.ker : Set A) ∧
        ¬ ∃ e : (ℚ ×ₗ q.ker) ≃+ A, Monotone e := by
  sorry

end OMA.S_mo_497642

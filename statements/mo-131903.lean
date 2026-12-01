import Mathlib

/-! # purely non-algebraic extension that is not separable
Source: https://mathoverflow.net/questions/131903

As worded, the requested example cannot exist: zero is algebraic in every
field extension. We state the stronger impossibility without imposing the
additional nonseparability condition.
-/
namespace OMA.S_mo_131903

theorem main : ¬ ∃ (k K : Type) (_ : Field k) (_ : Field K)
    (_ : Algebra k K), ∀ x : K, Transcendental k x := by sorry

end OMA.S_mo_131903

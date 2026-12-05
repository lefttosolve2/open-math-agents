import Mathlib

/-! # Is the module of Kähler differentials a coend?
https://mathoverflow.net/questions/360845

Use polynomial charts pointed at S-valued points. A substitution from the chart
(m,y) to (n,x) on coordinate algebras sends its m generators to polynomials
in n generators evaluating at x to y. The covariant module functor sends
this arrow to the evaluated Jacobian on free cotangent vectors. Take the
bifunctor constant in the contravariant slot. Its cowedges into M are given
on the free bases by the following families, with dinaturality for every
polynomial substitution (componentwise, so one polynomial suffices).
-/
namespace OMA.S_mo_360845
open scoped BigOperators KaehlerDifferential

structure Cowedge (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M] where
  app : (n : ℕ) → (Fin n → S) → Fin n → M
  dinat : ∀ (n m : ℕ) (x : Fin n → S) (p : Fin m → MvPolynomial (Fin n) R) (j : Fin m),
    app m (fun k => MvPolynomial.aeval x (p k)) j =
      ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i (p j)) • app n x i

theorem main : ∀ (R S : Type*) [CommRing R] [CommRing S] [Algebra R S],
    (∃ w : Cowedge R S Ω[S⁄R], ∀ n x i, w.app n x i = KaehlerDifferential.D R S (x i)) ∧
    ∀ (M : Type*) [AddCommGroup M] [Module S M] (w : Cowedge R S M),
      ∃! f : Ω[S⁄R] →ₗ[S] M, ∀ n x i, f (KaehlerDifferential.D R S (x i)) = w.app n x i := by sorry
end OMA.S_mo_360845

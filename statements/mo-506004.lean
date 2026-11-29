import Mathlib

namespace OMA.S_mo_506004

theorem main :
    ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] [Algebra (DualNumber k) A]
      [IsScalarTower k (DualNumber k) A] [FiniteDimensional k A],
      let e := algebraMap (DualNumber k) A DualNumber.eps
      (∀ x y : A, e*x = 0 → e*y = 0 → x*y = 0) →
      ∃ n : ℕ, ∃ f : A →ₐ[DualNumber k] Matrix (Fin n) (Fin n) (DualNumber k),
        Function.Injective f := by sorry

end OMA.S_mo_506004

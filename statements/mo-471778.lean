import Mathlib

namespace OMA.S_mo_471778

open scoped Quaternion

/-- Over a field of characteristic different from two, splitting a quaternion
algebra is equivalent to solving one norm conic. A point (x,y) on the conic
gives the displayed matrices for the quaternion generators. -/
theorem main :
    ∀ (F : Type*) [Field F] (a b : F), (2 : F) ≠ 0 → a ≠ 0 → b ≠ 0 →
      (Nonempty (ℍ[F,a,b] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) ↔
        ∃ x y : F, x^2 - a * y^2 = b) ∧
      ∀ x y : F, x^2 - a * y^2 = b →
        ∃ e : ℍ[F,a,b] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F,
          e (QuaternionAlgebra.Basis.self F).i = !![0, a; 1, 0] ∧
          e (QuaternionAlgebra.Basis.self F).j = !![x, -a*y; y, -x] := by
  sorry

end OMA.S_mo_471778

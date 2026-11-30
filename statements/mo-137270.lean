import Mathlib

/-!
# Exact left inversion of principal-part elliptic boundary systems

MathOverflow 137270, https://mathoverflow.net/questions/137270.
Each row of the interior or boundary operator has its own homogeneous order.
The coefficients are smooth. Ellipticity means that the interior symbol is injective at every nonzero
real covector. The factor i to the power of the row order is immaterial for
injectivity. A left inverse must recover each smooth solution on the domain
from its interior and boundary data.
-/

namespace OMA.S_mo_137270

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

structure PrincipalSystem (n components rows : ℕ) where
  order : Fin rows → ℕ
  terms : Fin rows → ℕ
  direction : (i : Fin rows) → Fin (terms i) → Fin (order i) → Fin n
  coefficient : (i : Fin rows) → Fin (terms i) → Fin components → Space n → ℝ

noncomputable def PrincipalSystem.symbol {n components rows : ℕ}
    (A : PrincipalSystem n components rows) (x ξ : Space n)
    (v : Fin components → ℝ) (i : Fin rows) : ℝ :=
  ∑ k, ∑ j, A.coefficient i k j x * (∏ t, ξ (A.direction i k t)) * v j

noncomputable def PrincipalSystem.apply {n components rows : ℕ}
    (A : PrincipalSystem n components rows) (u : Space n → Fin components → ℝ)
    (x : Space n) (i : Fin rows) : ℝ :=
  ∑ k, ∑ j, A.coefficient i k j x *
    iteratedFDeriv ℝ (A.order i) (fun y => u y j) x
      (fun t => PiLp.single 2 (A.direction i k t) 1)

def PrincipalSystem.Smooth {n components rows : ℕ} (A : PrincipalSystem n components rows) :
    Prop :=
  ∀ i k j, ContDiff ℝ ⊤ (A.coefficient i k j)

theorem main : ∀ (n components rows boundaryRows : ℕ) (Ω : Set (Space n)),
    0 < n → 0 < components → Ω.Nonempty → IsOpen Ω → IsPreconnected Ω →
    Bornology.IsBounded Ω →
    ∀ (L : PrincipalSystem n components rows) (B : PrincipalSystem n components boundaryRows),
      L.Smooth → B.Smooth →
      (∀ x ∈ Ω, ∀ ξ : Space n, ξ ≠ 0 → Function.Injective (L.symbol x ξ)) →
      ∃ R : ((Ω → Fin rows → ℝ) × (frontier Ω → Fin boundaryRows → ℝ)) →
        Ω → Fin components → ℝ,
        ∀ u : Space n → Fin components → ℝ, ContDiff ℝ ⊤ u →
          ∀ x : Ω, R (fun y => L.apply u y, fun y => B.apply u y) x = u x := by
  sorry

end OMA.S_mo_137270

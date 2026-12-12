import Mathlib

/-!
# MathOverflow 501437: Calculating an Induced Map on Local Cohomology Modules

Source: https://mathoverflow.net/questions/501437
Author: User4655908 (2025-10-09)

Let `R = k[x₁, x₂, x₃, y₁, y₂, y₃]` where `k` is a field of characteristic zero. Let
`J = ⟨Δ₁₂, Δ₂₃, Δ₁₃⟩` be the ideal of maximal minors of the generic `2 × 3` matrix
`((x₁, x₂, x₃), (y₁, y₂, y₃))`, where `Δᵢⱼ = xᵢ yⱼ - xⱼ yᵢ`, and let `I = ⟨x₁, y₁, Δ₂₃⟩`.
Since `J ⊆ I`, there is a canonical induced `R`-linear map on the third local cohomology
modules `H^3_I(R) ⟶ H^3_J(R)`. Determine whether this induced map is injective and/or
surjective: it is not injective, and it is surjective.
-/

namespace OMA.S_mo_501437

open CategoryTheory MvPolynomial

universe u

/-- Variables of the generic `2 × 3` matrix `((x₁, x₂, x₃), (y₁, y₂, y₃))`. -/
inductive MatrixVar : Type
  | x1 | x2 | x3 | y1 | y2 | y3
  deriving DecidableEq

/-- The six-variable polynomial ring `R = k[x₁, x₂, x₃, y₁, y₂, y₃]`. -/
abbrev PolyRing (k : Type u) [CommRing k] : Type u :=
  MvPolynomial MatrixVar k

/-- The maximal minor `Δ₁₂ = x₁ y₂ - x₂ y₁`. -/
noncomputable def delta12 (k : Type u) [CommRing k] : PolyRing k :=
  X .x1 * X .y2 - X .x2 * X .y1

/-- The maximal minor `Δ₂₃ = x₂ y₃ - x₃ y₂`. -/
noncomputable def delta23 (k : Type u) [CommRing k] : PolyRing k :=
  X .x2 * X .y3 - X .x3 * X .y2

/-- The maximal minor `Δ₁₃ = x₁ y₃ - x₃ y₁`. -/
noncomputable def delta13 (k : Type u) [CommRing k] : PolyRing k :=
  X .x1 * X .y3 - X .x3 * X .y1

/-- The ideal `J = ⟨Δ₁₂, Δ₂₃, Δ₁₃⟩` of maximal minors of the generic `2 × 3` matrix. -/
noncomputable def idealJ (k : Type u) [CommRing k] : Ideal (PolyRing k) :=
  Ideal.span {delta12 k, delta23 k, delta13 k}

/-- The ideal `I = ⟨x₁, y₁, Δ₂₃⟩`. -/
noncomputable def idealI (k : Type u) [CommRing k] : Ideal (PolyRing k) :=
  Ideal.span {X .x1, X .y1, delta23 k}

/-- For ideals `J ≤ I` in a commutative ring `R`, the canonical morphism `R/J^t ⟶ R/I^t` of
inverse systems of quotient modules indexed over `t : ℕ`. -/
def ringModIdealsOfLE {R : Type u} [CommRing R] {J I : Ideal R} (h : J ≤ I) :
    localCohomology.ringModIdeals (localCohomology.idealPowersDiagram J) ⟶
      localCohomology.ringModIdeals (localCohomology.idealPowersDiagram I) where
  app t := ModuleCat.ofHom
    (Submodule.mapQ (J ^ Opposite.unop t) (I ^ Opposite.unop t) LinearMap.id
      (Ideal.pow_right_mono h (Opposite.unop t)))
  naturality _ _ _ :=
    ModuleCat.hom_ext
      (Submodule.linearMap_qext (J ^ _) (LinearMap.ext fun _ => rfl))

/-- For ideals `J ≤ I` in a commutative ring `R`, the canonical induced natural transformation
`H^i_I ⟶ H^i_J` on local cohomology functors `varinjlim_t Ext^i_R(R/I^t, -) ⟶
varinjlim_t Ext^i_R(R/J^t, -)`. -/
noncomputable def localCohomologyOfLE {R : Type u} [CommRing R] {J I : Ideal R}
    (h : J ≤ I) (i : ℕ) : localCohomology I i ⟶ localCohomology J i :=
  Limits.colimMap
    (Functor.whiskerRight (NatTrans.op (ringModIdealsOfLE h))
      (Ext R (ModuleCat.{u} R) i))

/-- The canonical induced `R`-linear map `H^3_I(R) ⟶ H^3_J(R)` associated to the ideal
inclusion `h : J ≤ I` in `R = k[x₁, x₂, x₃, y₁, y₂, y₃]`. -/
noncomputable def inducedLocalCohomologyMap (k : Type u) [CommRing k]
    (h : idealJ k ≤ idealI k) :
    (localCohomology (idealI k) 3).obj (ModuleCat.of (PolyRing k) (PolyRing k)) ⟶
      (localCohomology (idealJ k) 3).obj (ModuleCat.of (PolyRing k) (PolyRing k)) :=
  (localCohomologyOfLE h 3).app (ModuleCat.of (PolyRing k) (PolyRing k))

/-- For every field `k` of characteristic zero, `J ⊆ I` and the canonical induced map
`H^3_I(R) ⟶ H^3_J(R)` on third local cohomology modules is not injective and is surjective. -/
theorem main :
    ∀ (k : Type u) [Field k] [CharZero k],
      ∃ h : idealJ k ≤ idealI k,
        ¬ Function.Injective (inducedLocalCohomologyMap k h).hom ∧
          Function.Surjective (inducedLocalCohomologyMap k h).hom := by
  sorry

end OMA.S_mo_501437

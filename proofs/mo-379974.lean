import OMAStatements.S_mo_379974

open CategoryTheory MonoidalCategory OMA.S_mo_379974

namespace OMA.Mo379974Helper

universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private theorem cls_eq {X Y : C} : cls X = cls Y ↔ Nonempty (X ≅ Y) :=
  ⟨Quotient.exact, @Quotient.sound C (isIsomorphicSetoid C) X Y⟩

private def classMul (x y : Classes C) : Classes C :=
  Quotient.liftOn₂ x y (fun A B => cls (A ⊗ B)) (by
    rintro A B A' B' ⟨e⟩ ⟨f⟩
    exact cls_eq.mpr ⟨tensorIso e f⟩)

private abbrev classMonoid : Monoid (Classes C) where
  one := cls (𝟙_ C)
  mul := classMul
  one_mul := by
    intro x
    induction x using Quotient.inductionOn with
    | _ X => exact cls_eq.mpr ⟨λ_ X⟩
  mul_one := by
    intro x
    induction x using Quotient.inductionOn with
    | _ X => exact cls_eq.mpr ⟨ρ_ X⟩
  mul_assoc := by
    intro x y z
    induction x using Quotient.inductionOn with
    | _ X =>
      induction y using Quotient.inductionOn with
      | _ Y =>
        induction z using Quotient.inductionOn with
        | _ Z => exact cls_eq.mpr ⟨α_ X Y Z⟩

private theorem unit_iff (X : C) :
    letI := classMonoid (C := C)
    TensorUnitLike X ↔ IsUnit (cls X) := by
  let := classMonoid (C := C)
  rw [isUnit_iff_exists]
  constructor
  · rintro ⟨Y, hl, hr⟩
    exact ⟨cls Y, cls_eq.mpr hl, cls_eq.mpr hr⟩
  · rintro ⟨y, hl, hr⟩
    induction y using Quotient.inductionOn with
    | _ Y => exact ⟨Y, cls_eq.mp hl, cls_eq.mp hr⟩

end OMA.Mo379974Helper

open OMA.Mo379974Helper

theorem OMA.solution : type_of% @OMA.S_mo_379974.main := by
  intro C hc hm
  let := classMonoid (C := C)
  refine ⟨classMonoid (C := C), rfl, fun _ _ => rfl, ?_⟩
  intro X
  constructor
  · rintro ⟨hn, hp⟩
    refine ⟨fun h => hn ((unit_iff X).mpr h), ?_⟩
    intro a b h
    induction a using Quotient.inductionOn with
    | _ A =>
      induction b using Quotient.inductionOn with
      | _ B =>
        exact (hp A B (cls_eq.mp h)).imp (unit_iff A).mp (unit_iff B).mp
  · intro h
    refine ⟨fun hu => h.not_isUnit ((unit_iff X).mp hu), ?_⟩
    intro A B e
    exact (h.isUnit_or_isUnit (cls_eq.mpr e)).imp (unit_iff A).mpr (unit_iff B).mpr

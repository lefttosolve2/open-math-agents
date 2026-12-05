import OMAStatements.S_mo_310624
open OMA.S_mo_310624
namespace OMAAux_S_mo_310624

theorem main_aux : ∀ {X Y Z : Type*} [AddCommMonoid X] [AddCommMonoid Y] [AddCommMonoid Z] (B : X →+ Y →+ Z) (x₁ x₂ : X) (y₁ y₂ : Y),
    B (x₁+x₂) (y₁+y₂) = B x₁ y₁ + B x₁ y₂ + B x₂ y₁ + B x₂ y₂  := by
  intro X Y Z _ _ _ B x₁ x₂ y₁ y₂
  simp only [map_add, AddMonoidHom.add_apply]
  abel
end OMAAux_S_mo_310624

theorem OMA.solution : type_of% @OMA.S_mo_310624.main := by exact @OMAAux_S_mo_310624.main_aux

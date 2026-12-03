import OMAStatements.S_mo_316655

open AlgebraicGeometry CategoryTheory

namespace OMA.P_mo_316655
open OMA.S_mo_316655

universe u

theorem solution : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsPreimmersion f →
    ((∃ (Z : Scheme.{u}) (i : X ⟶ Z) (j : Z ⟶ Y),
      IsClosedImmersion i ∧ IsOpenImmersion j ∧ i ≫ j = f) ↔
      IsLocallyClosed (Set.range f)) := by
  intro X Y f hf
  rw [← AlgebraicGeometry.IsImmersion.isImmersion_iff_exists]
  exact ⟨fun h => h.isLocallyClosed_range, fun h => ⟨h⟩⟩

end OMA.P_mo_316655

theorem OMA.solution : type_of% @OMA.S_mo_316655.main := OMA.P_mo_316655.solution

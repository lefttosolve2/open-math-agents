import OMAStatements.S_mo_394998
open OMA.S_mo_394998
open CategoryTheory
namespace OMAAux_S_mo_394998
open CategoryTheory
theorem main_aux : ∀ (C : Type) [Category.{0} C], (yoneda (C := C)).Full ∧ (yoneda (C := C)).Faithful  := by
  intro C _
  exact ⟨inferInstance, inferInstance⟩
end OMAAux_S_mo_394998

theorem OMA.solution : type_of% @OMA.S_mo_394998.main := by exact @OMAAux_S_mo_394998.main_aux

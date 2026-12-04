import OMAStatements.S_mo_478461

open scoped Simplicial

namespace OMA.X_mo_478461

open CategoryTheory CategoryTheory.Limits SimplexCategory OMA.S_mo_478461

private def quotient : ⦋1⦌ ⟶ ⦋0⦌ := const _ _ 0
private def vertex : ⦋0⦌ ⟶ ⦋1⦌ := const _ _ 0
private def edge : ⦋1⦌ ⟶ ⦋1⦌ := quotient ≫ vertex

private instance quotient_epi : Epi quotient := (SimplexCategory.epi_iff_surjective).2 fun a => by
  refine ⟨0, ?_⟩
  change (0 : Fin 1) = a
  exact @Subsingleton.elim (Fin 1) inferInstance _ _

private instance vertex_mono : Mono vertex := (SimplexCategory.mono_iff_injective).2 fun x y _ => by
  exact @Subsingleton.elim (Fin 1) inferInstance _ _

private theorem middle : HasMiddle edge edge edge edge := by
  refine ⟨⦋0⦌, ⦋0⦌, ⦋0⦌, ⦋0⦌, ⦋0⦌, quotient, quotient, vertex, vertex,
    quotient, quotient, vertex, vertex, 𝟙 _, 𝟙 _, 𝟙 _, 𝟙 _,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact IsPushout.of_horiz_isIso_epi ⟨rfl⟩
  · exact IsPullback.of_horiz_isIso_mono ⟨rfl⟩
  · have h : vertex ≫ quotient = 𝟙 _ := by simp [vertex, quotient]
    simpa using h.symm
  · have h : vertex ≫ quotient = 𝟙 _ := by simp [vertex, quotient]
    simpa using h.symm

private theorem no_relative : ¬ RelativeBicartesian edge edge edge edge := by
  intro h
  let _ : IsIso quotient := h.2.1 ⦋0⦌ quotient vertex vertex inferInstance rfl rfl
  have hi := (SimplexCategory.mono_iff_injective (f := quotient)).1 (inferInstance : Mono quotient)
  have he : (0 : Fin 2) = 1 := hi (a₁ := 0) (a₂ := 1) rfl
  exact (by decide : (0 : Fin 2) ≠ 1) he

end OMA.X_mo_478461

open CategoryTheory SimplexCategory OMA.X_mo_478461 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478461.main) := by
  intro h
  exact no_relative ((h ⦋1⦌ ⦋1⦌ ⦋1⦌ ⦋1⦌ edge edge edge edge rfl).1 rfl)

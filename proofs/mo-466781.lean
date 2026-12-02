import OMAStatements.S_mo_466781
import Mathlib

/-!
For `φ : X ≅ Y`, naturality gives `a_Y = φ⁻¹ ≫ a_X ≫ φ**`. Moving `φ**` across `ev` turns it
into `φ*` (`rightAdjointMate_comp_evaluation`), the interchange law moves `φ*` next to `coev_Y`,
where it becomes `φ` (`coevaluation_comp_rightAdjointMate`), and `φ ≫ φ⁻¹ = 𝟙` leaves `dim X`.
-/

open CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_466781.main := by
  intro C _ _ _ P X Y ⟨φ⟩
  have hj : (P.j Y).hom = φ.inv ≫ (P.j X).hom ≫ OMA.S_mo_466781.ddMap φ.hom := by
    rw [← P.naturality, Iso.inv_hom_id_assoc]
  simp only [OMA.S_mo_466781.dim, OMA.S_mo_466781.leftTrace, Category.id_comp, hj,
    OMA.S_mo_466781.ddMap, OMA.S_mo_466781.d, OMA.S_mo_466781.dd]
  rw [comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  rw [rightAdjointMate_comp_evaluation]
  rw [← whisker_exchange_assoc]
  rw [← whisker_exchange_assoc]
  rw [coevaluation_comp_rightAdjointMate_assoc]
  rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

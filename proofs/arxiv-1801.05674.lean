import OMAStatements.S_arxiv_1801_05674
import Mathlib
open CategoryTheory OMA.S_arxiv_1801_05674
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_05674.main) := by
  intro h
  have e := h ℚ ℚ ⟨inferInstance, inferInstance⟩
  have r : Ring.jacobson ℚ = ⊥ := IsSemisimpleModule.jacobson_eq_bot ℚ ℚ
  rw [r] at e
  have z : injectiveDimension (ModuleCat.of ℚ (↥(⊥ : Ideal ℚ))) = ⊥ := by
    apply (injectiveDimension_eq_bot_iff _).mpr
    apply ModuleCat.isZero_iff_subsingleton.mpr
    change Subsingleton (↥(⊥ : Ideal ℚ))
    infer_instance
  have b := le_iSup (fun M : ModuleCat.{0} ℚ => projectiveDimension M) (ModuleCat.of ℚ ℚ)
  change _ ≤ leftGlobalDimension ℚ at b
  rw [← e, z] at b
  have v := (projectiveDimension_eq_bot_iff _).mp (le_bot_iff.mp b)
  exact not_subsingleton ℚ (ModuleCat.isZero_iff_subsingleton.mp v)
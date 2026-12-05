import OMAStatements.S_mo_304683
import Mathlib

/-! An embedding is a homeomorphism onto its range; the forecast map is `φ ∘ f` composed with the
inverse of that homeomorphism. -/

theorem OMA.solution : type_of% @OMA.S_mo_304683.main := by
  intro M V W _ _ _ f φ Φ hf hφ hΦ
  refine ⟨fun y => φ (f (hΦ.toHomeomorph.symm y)), ?_, ?_⟩
  · exact hφ.comp (hf.comp hΦ.toHomeomorph.symm.continuous)
  · intro x
    exact congrArg (fun m => φ (f m)) (hΦ.toHomeomorph_symm_apply x)

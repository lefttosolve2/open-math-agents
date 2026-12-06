import OMAStatements.S_mo_304683
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304683.main := by
  intro M V W _ _ _ f φ Φ hf hφ hΦ
  let e := hΦ.toHomeomorph
  refine ⟨fun y => φ (f (e.symm y)), hφ.comp (hf.comp e.symm.continuous), fun x => ?_⟩
  have : e.symm ⟨Φ x, ⟨x, rfl⟩⟩ = x := by
    apply e.injective
    rw [Homeomorph.apply_symm_apply]
    rfl
  simp only [this]

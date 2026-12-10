import OMAStatements.S_mo_269461

open OMA.S_mo_269461
open AlgebraicGeometry CategoryTheory
universe u

theorem OMA.solution : type_of% @OMA.S_mo_269461.main := by
  intro k _ X _ p
  obtain ⟨R, f, hf⟩ := (compactSpace_iff_exists (X := X)).mp inferInstance
  exact ⟨Spec R, inferInstance, f ≫ p, f, rfl, ⟨hf⟩⟩

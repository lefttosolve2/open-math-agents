import OMAStatements.S_mo_468450
import Mathlib

-- AI-assisted (Claude). Credit @timlantin. MO 468450.
-- Yoneda: a natural family g is postcomposition with g X (id X), uniquely.

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_468450.main := by
  intro C _ X Y g hg
  refine ⟨g X (𝟙 X), fun Z h => ?_, fun f hf => ?_⟩
  · have key := hg h (𝟙 X)
    rwa [Category.comp_id] at key
  · have key := hf X (𝟙 X)
    rw [Category.id_comp] at key
    exact key.symm

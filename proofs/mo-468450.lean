import OMAStatements.S_mo_468450

/-! Proof for mo-468450 (Yoneda): `f := g X (𝟙 X)`; naturality gives `g Z h = h ≫ f`, and
any such `f'` equals `g X (𝟙 X) = 𝟙 X ≫ f'`. -/

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_468450.main := by
  intro C _ X Y g hg
  refine ⟨g X (𝟙 X), fun Z h => ?_, fun f' hf' => ?_⟩
  · rw [← hg h (𝟙 X), Category.comp_id]
  · rw [hf' X (𝟙 X), Category.id_comp]

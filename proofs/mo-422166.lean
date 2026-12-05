import OMAStatements.S_mo_422166
import Mathlib
open CategoryTheory
theorem OMA.solution : type_of% @OMA.S_mo_422166.main := by
  constructor
  · intro C c D d obj map inj mid mcomp
    exact ⟨{ d with
      id_comp := by
        intro X Y f
        apply inj X Y
        simp only [mcomp, mid, Category.id_comp]
      comp_id := by
        intro X Y f
        apply inj X Y
        simp only [mcomp, mid, Category.comp_id]
      assoc := by
        intro W X Y Z f g h
        apply inj W Z
        simp only [mcomp, Category.assoc] }⟩
  · intro C c mc D d md F faithful data
    exact ⟨Monoidal.induced F data⟩

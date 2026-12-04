import OMAStatements.S_mo_380698
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380698.main := by
  intro X _
  have hinv : ∀ p : X × X, Prod.swap (Prod.swap p) = p := by
    intro p
    cases p
    rfl
  have hfix : ∀ p : X × X, Prod.swap p = p ↔ p.1 = p.2 := by
    intro p
    constructor
    · intro h
      exact (congrArg Prod.fst h).symm
    · intro h
      cases p with
      | mk a b =>
        simp only [Prod.swap, Prod.mk.injEq]
        exact ⟨h.symm, h⟩
  let e : X ≃ {p : X × X // p.1 = p.2} :=
    { toFun := fun x => ⟨(x, x), rfl⟩
      invFun := fun p => p.1.1
      left_inv := by intro x; rfl
      right_inv := by
        intro p
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact p.2 }
  have he : Continuous e := by
    apply Continuous.subtype_mk
    · fun_prop
  have he' : Continuous e.symm := by
    exact continuous_fst.comp continuous_subtype_val
  exact ⟨hinv, hfix, ⟨Homeomorph.mk e he he'⟩⟩

import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.Limits.Indization.Category

/-!
# Adjunction between Pro and Ind Completions

Source: https://mathoverflow.net/questions/102967

Let `C` be a small category with finite limits and finite colimits. Its Ind-completion `Ind C`
comes with the canonical full embedding `Ind.yoneda : C ⥤ Ind C`, and its Pro-completion
`Pro C := (Ind Cᵒᵖ)ᵒᵖ` comes with the dual full embedding
`proYoneda C := (Ind.yoneda (C := Cᵒᵖ)).rightOp : C ⥤ Pro C`. There is an adjunction `F ⊣ U`
where `U : Pro C ⥤ Ind C` is the unique cofiltered-limit-preserving extension of
`Ind.yoneda : C ⥤ Ind C` along `proYoneda C`, and `F : Ind C ⥤ Pro C` is the unique
filtered-colimit-preserving extension of `proYoneda C : C ⥤ Pro C` along `Ind.yoneda`.

The question asks whether `U` and `F` are always faithful and preserve both epimorphisms and
monomorphisms.
-/

namespace OMA.S_mo_102967

open CategoryTheory CategoryTheory.Limits

/-- The Pro-completion of a small category `C`, defined as the opposite of `Ind Cᵒᵖ`. -/
abbrev Pro (C : Type) [SmallCategory C] : Type 1 :=
  (Ind Cᵒᵖ)ᵒᵖ

/-- The canonical full embedding of `C` into its Pro-completion `Pro C`. -/
noncomputable def proYoneda (C : Type) [SmallCategory C] : C ⥤ Pro C :=
  (Ind.yoneda (C := Cᵒᵖ)).rightOp

/-- For every small category `C` with finite limits and finite colimits, the adjoint functors
`F : Ind C ⥤ Pro C` and `U : Pro C ⥤ Ind C` extending `proYoneda C` and `Ind.yoneda` are both
faithful and both preserve epimorphisms and monomorphisms. -/
theorem main :
    ∀ (C : Type) [SmallCategory C] [HasFiniteLimits C] [HasFiniteColimits C]
      (F : Ind C ⥤ Pro C) (U : Pro C ⥤ Ind C),
      (F ⊣ U) →
      (Ind.yoneda ⋙ F ≅ proYoneda C) →
      (proYoneda C ⋙ U ≅ Ind.yoneda) →
      U.Faithful ∧ F.Faithful ∧
        U.PreservesEpimorphisms ∧ U.PreservesMonomorphisms ∧
        F.PreservesEpimorphisms ∧ F.PreservesMonomorphisms := by
  sorry

end OMA.S_mo_102967

import Mathlib

/-!
# Help with a step in Dubuc's adjoint triangle theorem

Source: https://mathoverflow.net/questions/500554
Credit: @bufoproover

Let `A`, `B`, and `C` be arbitrary categories. Let `R : A ⥤ B` and
`U : B ⥤ C` have the given adjunctions `F ⊣ U` and `F' ⊣ U ∘ R`,
where `U ∘ R` means first `R`, then `U`, and is written `R ⋙ U` in Lean.
Write `FU = F ∘ U` and let `ε : FU ⟶ 𝟭 B` be the counit of `F ⊣ U`.

Assume that `A` has coequalizers of all parallel pairs and that the canonical
cofork with arrows `FUε, εFU : FUFU ⟶ FU` and leg `ε : FU ⟶ 𝟭 B`
is a coequalizer in `B ⥤ B`, not a family of pointwise coequalizers.
At `X : B`, the two parallel arrows have components `FU.map (ε.app X)`
and `ε.app (FU.obj X)`, respectively.

Is `εR : FU ∘ R ⟶ R` an epimorphism in `A ⥤ B`? Here `εR` is
right whiskering in the source's composition convention: its component
at `a : A` is `ε.app (R.obj a)`. The conclusion asks for right cancellation
against natural transformations, not for each component to be epic.
-/

namespace OMA.S_mo_500554

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∀ {A : Type*} {B : Type*} {C : Type*}
      [Category A] [Category B] [Category C] [HasCoequalizers A]
      (R : A ⥤ B) (U : B ⥤ C) (F : C ⥤ B) (F' : C ⥤ A)
      (adj : F ⊣ U),
      (F' ⊣ (R ⋙ U)) →
      IsColimit
        (show Cofork (Functor.whiskerRight adj.counit (U ⋙ F))
            (Functor.whiskerLeft (U ⋙ F) adj.counit) from
          Cofork.ofπ adj.counit (by
            apply NatTrans.ext
            funext X
            exact adj.counit.naturality (adj.counit.app X))) →
      Epi (Functor.whiskerLeft R adj.counit) := by
  sorry

end OMA.S_mo_500554

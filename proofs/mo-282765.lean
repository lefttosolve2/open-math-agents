import OMAStatements.S_mo_282765
import Mathlib

/-!
Everything is a direct construction: lifts with `ULift`, subtypes for comprehension,
`small_self` for the smallness of types of the next universe, `Function.surjInv` for
sections, `Cat.of` and `ULiftHom.equiv` for the category of categories. Non-smallness of
`Cat` comes from the injection sending a type to itself with the discrete category
structure (morphisms are subtypes of the type itself), together with `not_small_type`.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_282765.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X
    refine ⟨{p : X × type_of% X // p.2 = X}, ⟨{ toFun := fun x => ⟨(x, X), rfl⟩
                                                invFun := fun p => p.1.1
                                                left_inv := fun _ => rfl
                                                right_inv := ?_ }⟩⟩
    rintro ⟨⟨x, T⟩, h⟩
    dsimp only at h
    subst h
    rfl
  · intro P
    refine ⟨{X // P X}, Subtype.val, Subtype.val_injective, fun X => ?_⟩
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro h
      exact ⟨⟨X, h⟩, rfl⟩
  · intro X P F r
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  · intro X Y f hf
    exact ⟨Function.surjInv hf, Function.injective_surjInv hf, funext (Function.surjInv_eq hf)⟩
  · intro X _
    exact ⟨Cat.of X, rfl⟩
  · intro C D
    exact ⟨fun f g h => Cat.ext h, fun F => ⟨Cat.Hom.ofFunctor F, rfl⟩⟩
  · intro C
    rfl
  · intro C D E f g
    rfl
  · exact ⟨Cat.of (ULiftHom.{u_1 + 1} Cat), ⟨ULiftHom.equiv⟩⟩
  · refine ⟨inferInstance, fun hs => ?_⟩
    obtain ⟨T, -⟩ := hs.equiv_small
    let g := fun X : type_of% T => @Cat.of X
      { Hom := fun a b => {x : X // x = a ∧ a = b}
        id := fun a => ⟨a, rfl, rfl⟩
        comp := fun f g => ⟨_, rfl, f.2.2.trans g.2.2⟩
        id_comp := fun f => Subtype.ext f.2.1.symm
        comp_id := fun f => Subtype.ext f.2.1.symm
        assoc := fun _ _ _ => rfl }
    have hg : Function.Injective g := fun X Y h =>
      congrArg Bundled.α h
    exact not_small_type.{_, 0} (small_of_injective hg)
  · refine ⟨inferInstance, fun hs => ?_⟩
    obtain ⟨T, -⟩ := hs.equiv_small
    let g := fun X : type_of% T => @Cat.of X
      { Hom := fun a b => {x : X // x = a ∧ a = b}
        id := fun a => ⟨a, rfl, rfl⟩
        comp := fun f g => ⟨_, rfl, f.2.2.trans g.2.2⟩
        id_comp := fun f => Subtype.ext f.2.1.symm
        comp_id := fun f => Subtype.ext f.2.1.symm
        assoc := fun _ _ _ => rfl }
    have hg : Function.Injective
        (fun X => (⟨g X, g X, 𝟙 _⟩ : OMA.S_mo_282765.Arrows)) := fun X Y h =>
      congrArg (fun A : OMA.S_mo_282765.Arrows => A.1.α) h
    exact not_small_type.{_, 0} (small_of_injective hg)

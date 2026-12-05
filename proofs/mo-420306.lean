import OMAStatements.S_mo_420306
import Mathlib

open CategoryTheory Opposite OMA.S_mo_420306

theorem OMA.solution : type_of% @OMA.S_mo_420306.main := by
  intro X Y _ _ f e he
  let g : C(X, X) := ⟨fun x => e.symm ((e x).1, origin), by fun_prop⟩
  have hg (x : X) : f (g x) = origin := by
    rw [← he]; exact congrArg Prod.snd (e.apply_symm_apply _)
  let r : C(X, {x : X // f x = origin}) := ⟨fun x => ⟨g x, hg x⟩, g.continuous.subtype_mk _⟩
  have hr (x : {x : X // f x = origin}) : r x.val = x := by
    apply Subtype.ext
    change e.symm ((e x.val).1, origin) = x.val
    have hp : ((e x.val).1, origin) = e x.val := by
      apply Prod.ext
      · rfl
      · exact ((he x.val).trans x.property).symm
    exact (congrArg e.symm hp).trans (e.symm_apply_apply x.val)
  refine ⟨r, hr, ?_⟩
  intro H
  dsimp [specialisation]
  let i : C({x : X // f x = origin}, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have h : TopCat.ofHom i ≫ TopCat.ofHom r = 𝟙 _ := TopCat.ext hr
  have hop : (TopCat.ofHom r).op ≫ (TopCat.ofHom i).op = 𝟙 _ := congrArg Quiver.Hom.op h
  have hh := H.map_comp (TopCat.ofHom r).op (TopCat.ofHom i).op
  rw [hop, H.map_id] at hh
  apply Function.LeftInverse.injective (g := H.map (TopCat.ofHom i).op)
  intro x
  exact (ConcreteCategory.congr_hom hh x).symm

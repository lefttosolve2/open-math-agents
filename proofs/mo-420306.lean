import OMAStatements.S_mo_420306
import Mathlib

open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_420306.main := by
  intro X Y _ _ f e hyp
  have hmem : ∀ y : Y, f (e.symm (y, OMA.S_mo_420306.origin)) = OMA.S_mo_420306.origin := by
    intro y
    rw [← hyp, Homeomorph.apply_symm_apply]
  have hcont : Continuous (fun x : X => e.symm ((e x).1, OMA.S_mo_420306.origin)) := by
    fun_prop
  have key : ∃ r : C(X, {x : X // f x = OMA.S_mo_420306.origin}),
      ∀ x : {x : X // f x = OMA.S_mo_420306.origin}, r x.val = x := by
    refine ⟨⟨fun x => ⟨e.symm ((e x).1, OMA.S_mo_420306.origin), hmem _⟩,
      hcont.subtype_mk _⟩, ?_⟩
    intro x
    apply Subtype.ext
    show e.symm ((e x.1).1, OMA.S_mo_420306.origin) = x.1
    have h2 : ((e x.1).1, OMA.S_mo_420306.origin) = e x.1 :=
      Prod.ext rfl (by rw [hyp, x.2])
    rw [h2, Homeomorph.symm_apply_apply]
  obtain ⟨r, hr⟩ := key
  refine ⟨r, hr, fun H => ?_⟩
  let i : C({x : X // f x = OMA.S_mo_420306.origin}, X) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hcomp : TopCat.ofHom i ≫ TopCat.ofHom r =
      𝟙 (TopCat.of {x : X // f x = OMA.S_mo_420306.origin}) := by
    ext x
    exact congrArg Subtype.val (hr x)
  have hleft : Function.LeftInverse (H.map (TopCat.ofHom i).op)
      (OMA.S_mo_420306.specialisation r H) := by
    intro a
    unfold OMA.S_mo_420306.specialisation
    rw [← Functor.map_comp_apply, ← op_comp, hcomp, op_id,
      Functor.map_id_apply]
  exact hleft.injective

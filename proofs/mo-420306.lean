import OMAStatements.S_mo_420306
open OMA.S_mo_420306
open CategoryTheory Opposite
namespace OMAAux_S_mo_420306
open CategoryTheory
theorem main_aux : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Disk)) (e : X ≃ₜ Y × Disk), (∀ x, (e x).2 = f x) →
    ∃ r : C(X, {x : X // f x = origin}),
      (∀ x : {x : X // f x = origin}, r x.val = x) ∧
      ∀ H : TopCatᵒᵖ ⥤ Type, Function.Injective (specialisation r H)  := by
  intro X Y _ _ f e hf
  let r0 : X → {x : X // f x = origin} := fun x =>
    ⟨e.symm ((e x).1, origin), by
      rw [← hf, e.apply_symm_apply]⟩
  have hr : Continuous r0 := by
    apply Continuous.subtype_mk
    exact e.symm.continuous.comp ((continuous_fst.comp e.continuous).prodMk continuous_const)
  let r : C(X, {x : X // f x = origin}) := ⟨r0, hr⟩
  have hsec : ∀ x : {x : X // f x = origin}, r x.val = x := by
    intro x
    apply Subtype.ext
    show e.symm ((e x.val).1, origin) = x.val
    have : ((e x.val).1, origin) = e x.val := by
      apply Prod.ext
      · rfl
      · simp only
        rw [hf, x.2]
    rw [this, e.symm_apply_apply]
  refine ⟨r, hsec, ?_⟩
  intro H
  let i : C({x : X // f x = origin}, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcomp : TopCat.ofHom i ≫ TopCat.ofHom r = 𝟙 (TopCat.of {x : X // f x = origin}) := by
    ext x
    exact congrArg Subtype.val (hsec x)
  have h2 : H.map (TopCat.ofHom r).op ≫ H.map (TopCat.ofHom i).op = 𝟙 _ := by
    rw [← H.map_comp, ← op_comp, hcomp, op_id, H.map_id]
  apply Function.LeftInverse.injective (g := fun y => H.map (TopCat.ofHom i).op y)
  intro y
  have := ConcreteCategory.congr_hom h2 y
  exact this
end OMAAux_S_mo_420306

theorem OMA.solution : type_of% @OMA.S_mo_420306.main := by exact @OMAAux_S_mo_420306.main_aux

import OMAStatements.S_mo_301625
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

open CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_301625

namespace OMA

private def rest {G H : Type} [Category.{0} G] [Category.{0} H] (f : G ⥤ H) :=
  (Functor.whiskeringLeft G H (Type 0)).obj f

private def unit {G H : Type} [Category.{0} G] [Category.{0} H] (f : G ⥤ H) :
    (coyoneda : Gᵒᵖ ⥤ (G ⥤ Type 0)) ⟶ (f.op ⋙ coyoneda) ⋙ rest f where
  app g :=
    { app := fun a => ↾fun (p : g.unop ⟶ a) => f.map p
      naturality := by
        intro a b p
        ext q
        change f.map (q ≫ p) = f.map q ≫ f.map p
        exact f.map_comp _ _ }
  naturality := by
    intro a b p
    ext c q
    change f.map (p.unop ≫ q) = f.map p.unop ≫ f.map q
    exact f.map_comp _ _

set_option maxHeartbeats 3000000 in
private theorem kan {G H : Type} [Category.{0} G] [Category.{0} H] (f : G ⥤ H) :
    (rest f).IsLeftKanExtension (unit f) := by
  let L : Gᵒᵖ ⥤ (H ⥤ Type 0) := f.op ⋙ coyoneda
  let E : Functor.LeftExtension L coyoneda := Functor.LeftExtension.mk (rest f) (unit f)
  suffices h : E.IsPointwiseLeftKanExtension from h.isLeftKanExtension
  intro Y
  let j (a : G) (x : Y.obj (f.obj a)) : CostructuredArrow L Y :=
    CostructuredArrow.mk (coyonedaEquiv.symm x : L.obj (op a) ⟶ Y)
  let inc (a : G) (x : Y.obj (f.obj a)) (b : G) (p : a ⟶ b) :
      ((E.coconeAt Y).pt).obj b := Y.map (f.map p) x
  have inc_eq (a : G) (x : Y.obj (f.obj a)) (b : G) (p : a ⟶ b) :
      ((E.coconeAt Y).ι.app (j a x)).app b p = inc a x b p := rfl
  change IsColimit (E.coconeAt Y)
  refine { desc := fun s => ?_, fac := ?_, uniq := ?_ }
  · refine
      { app := fun a => ↾fun x => (s.ι.app (j a x)).app a (𝟙 a)
        naturality := ?_ }
    intro a b p
    ext x
    change Y.obj (f.obj a) at x
    change (s.ι.app (j b (Y.map (f.map p) x))).app b (𝟙 b) =
      s.pt.map p ((s.ι.app (j a x)).app a (𝟙 a))
    let k : j b (Y.map (f.map p) x) ⟶ j a x :=
      CostructuredArrow.homMk p.op (by
        change coyoneda.map (f.map p).op ≫ coyonedaEquiv.symm x = _
        exact (coyonedaEquiv_symm_map (f.map p) x).symm)
    have h := NatTrans.congr_app (s.w k) b
    have h' := congrArg (fun t => t (𝟙 b)) h
    change (s.ι.app (j a x)).app b (p ≫ 𝟙 b) =
      (s.ι.app (j b (Y.map (f.map p) x))).app b (𝟙 b) at h'
    have hh := congrArg (fun (z : a ⟶ b) => (s.ι.app (j a x)).app b z) (Category.comp_id p)
    have hn := NatTrans.naturality_apply (s.ι.app (j a x)) p (𝟙 a)
    change (s.ι.app (j a x)).app b (𝟙 a ≫ p) = s.pt.map p ((s.ι.app (j a x)).app a (𝟙 a)) at hn
    have hi := congrArg (fun (z : a ⟶ b) => (s.ι.app (j a x)).app b z) (Category.id_comp p)
    exact h'.symm.trans (hh.trans (hi.symm.trans hn))
  · intro s q
    ext b p
    change q.left.unop ⟶ b at p
    change (s.ι.app (j b (q.hom.app (f.obj b) (f.map p)))).app b (𝟙 b) =
      (s.ι.app q).app b p
    let k : j b (q.hom.app (f.obj b) (f.map p)) ⟶ q :=
      CostructuredArrow.homMk p.op (by
        apply coyonedaEquiv.injective
        change coyonedaEquiv (coyoneda.map (f.map p).op ≫ q.hom) =
          coyonedaEquiv (coyonedaEquiv.symm (q.hom.app (f.obj b) (f.map p)))
        rw [Equiv.apply_symm_apply, coyonedaEquiv_comp, coyonedaEquiv_coyoneda_map])
    have h := congrArg (fun t => t (𝟙 b)) (NatTrans.congr_app (s.w k) b)
    change (s.ι.app q).app b (p ≫ 𝟙 b) =
      (s.ι.app (j b (q.hom.app (f.obj b) (f.map p)))).app b (𝟙 b) at h
    have hh := congrArg (fun (z : q.left.unop ⟶ b) => (s.ι.app q).app b z) (Category.comp_id p)
    exact h.symm.trans hh
  · intro s m hm
    ext a x
    change Y.obj (f.obj a) at x
    have h := congrArg (fun t => t (𝟙 a)) (NatTrans.congr_app (hm (j a x)) a)
    change m.app a (Y.map (f.map (𝟙 a)) x) = (s.ι.app (j a x)).app a (𝟙 a) at h
    have hx : Y.map (f.map (𝟙 a)) x = x := by
      rw [f.map_id]
      exact Y.map_id_apply (f.obj a) x
    exact (congrArg (fun z => m.app a z) hx).symm.trans h

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_301625.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ f
    refine ⟨unit f, kan f, ⟨?_⟩⟩
    refine { app := fun X => Functor.whiskerRight (unit f) X, naturality := ?_ }
    intro X Y t
    ext1
    funext g
    exact (t.naturality ((unit f).app g)).symm
  · let f : Discrete Bool ⥤ Discrete Unit := Discrete.functor (fun _ => ⟨()⟩)
    refine ⟨Discrete Bool, Discrete Unit, inferInstance, inferInstance, f, ⟨?_⟩⟩
    intro e
    let a : Discrete Bool := ⟨false⟩
    let b : Discrete Bool := ⟨true⟩
    have h : a ⟶ b := (e.inv.app (op a)).app b (𝟙 (f.obj a))
    exact Bool.false_ne_true (Discrete.eq_of_hom h)
  · intro A B f a b h
    simpa using congrArg f (Set.mem_singleton_iff.mp h)


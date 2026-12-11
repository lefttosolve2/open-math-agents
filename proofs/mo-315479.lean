import OMAStatements.S_mo_315479
import Mathlib

open OMA.S_mo_315479

namespace OMA.P_mo_315479

universe u

variable {C D : PreaddCat.{u}}

lemma cancel_left {X Y : C.Obj} {a b c : C.Hom X Y}
    (h : C.add a b = C.add a c) : b = c := by
  have e := congrArg (C.add (C.neg a)) h
  simpa only [← C.add_assoc, C.neg_add_cancel, C.zero_add] using e

lemma zero_right {X Y : C.Obj} (a : C.Hom X Y) : C.add a (C.zero X Y) = a := by
  rw [C.add_comm, C.zero_add]

lemma add_self_zero {X Y : C.Obj} (a : C.Hom X Y) (h : C.add a a = a) : a = C.zero X Y := by
  apply cancel_left (a := a)
  rw [h, zero_right]

lemma comp_zero {X Y Z : C.Obj} (a : C.Hom X Y) : C.comp a (C.zero Y Z) = C.zero X Z := by
  apply add_self_zero
  rw [← C.comp_add, C.zero_add]

lemma zero_comp {X Y Z : C.Obj} (b : C.Hom Y Z) : C.comp (C.zero X Y) b = C.zero X Z := by
  apply add_self_zero
  rw [← C.add_comp, C.zero_add]

lemma map_zero (F : AddFunctor C D) (X Y : C.Obj) : F.map (C.zero X Y) = D.zero (F.obj X) (F.obj Y) := by
  apply add_self_zero
  rw [← F.map_add, C.zero_add]

lemma adj_inj {L : AddFunctor C D} {R : AddFunctor D C} (A : Adjunction L R)
   {X : C.Obj} {Y : D.Obj} {h k : D.Hom (L.obj X) Y}
   (e : C.comp (A.unit X) (R.map h) = C.comp (A.unit X) (R.map k)) : h = k := by
  have v := congrArg (fun t => D.comp (L.map t) (A.counit Y)) e
  simpa only [L.map_comp, D.comp_assoc, A.counit_nat, ← D.comp_assoc, A.left_tri, D.id_comp] using v

lemma adj_back {L : AddFunctor C D} {R : AddFunctor D C} (A : Adjunction L R)
   {X : C.Obj} {Y : D.Obj} (k : C.Hom X (R.obj Y)) :
   C.comp (A.unit X) (R.map (D.comp (L.map k) (A.counit Y))) = k := by
  rw [R.map_comp, ← C.comp_assoc, ← A.unit_nat, C.comp_assoc, A.right_tri, C.comp_id]

lemma adj_vanish {L : AddFunctor C D} {R : AddFunctor D C} (A : Adjunction L R)
   {X : C.Obj} {Y : D.Obj} (H : ∀ k : C.Hom X (R.obj Y), k = C.zero X (R.obj Y))
   (h : D.Hom (L.obj X) Y) : h = D.zero (L.obj X) Y := by
  apply adj_inj A
  exact (H _).trans (H _).symm

lemma shift_vanish (T : TriangulatedData C) {X Y : C.Obj}
    (H : ∀ k : C.Hom (T.unshift.obj X) Y, k = C.zero _ _) (k : C.Hom X (T.shift.obj Y)) : k = C.zero _ _ := by
  have e := adj_back T.unshift_adj k
  rw [H (C.comp (T.unshift.map k) (T.unshift_adj.counit Y)), map_zero, comp_zero] at e
  exact e.symm

lemma exact_bijective (T : TriangulatedData C) {X Y Z G : C.Obj}
    {a : C.Hom X Y} {b : C.Hom Y Z} {c : C.Hom Z (T.shift.obj X)}
    (tr : T.DistTriangle a b c) (H : ∀ k : C.Hom Z G, k = C.zero _ _)
    (H' : ∀ k : C.Hom Z (T.shift.obj G), k = C.zero _ _) :
    IsBijective (fun h : C.Hom Y G => C.comp a h) := by
  constructor
  · intro h k e
    change C.comp a h = C.comp a k at e
    have z : ∃ l : C.Hom Y G, C.add k l = h := by
      refine ⟨C.add (C.neg k) h, ?_⟩
      rw [← C.add_assoc, C.add_comm k, C.neg_add_cancel, C.zero_add]
    obtain ⟨l, hl⟩ := z
    have el : C.comp a l = C.zero X G := by
      apply cancel_left (a := C.comp a k)
      rw [← C.comp_add, hl, e, zero_right]
    obtain ⟨m, hm⟩ := (T.hom_exact_mid tr G l).mp el
    rw [H m, comp_zero] at hm
    rw [← hm, zero_right] at hl
    exact hl.symm
  · intro k
    exact (T.hom_exact_left tr G k).mpr (H' _)

lemma coh_vanish (A : ArrowDerivatorData.{u}) (B : BousfieldData A)
    {U : A.C.Obj} {g : A.C2.Obj} (hu : B.IsAcyclic U) (hg : IsLocal B (A.eval1.obj g)) :
    (∀ h : A.C2.Hom (A.lkan1.obj U) g, h = A.C2.zero _ _) ∧
    (∀ h : A.C2.Hom (A.lkan1.obj U) (A.triC2.shift.obj g), h = A.C2.zero _ _) := by
  constructor
  · exact adj_vanish A.adj1 (hg U hu)
  · apply adj_vanish A.adj1
    intro k
    let i := A.eval1_shift g
    have h := shift_vanish A.triC (hg _ (B.acyclic_unshift U hu)) (A.C.comp k i.hom)
    have e := congrArg (fun l => A.C.comp l i.inv) h
    simpa only [A.C.comp_assoc, i.hom_inv, A.C.comp_id, zero_comp] using e

lemma eval_bijective (A : ArrowDerivatorData.{u}) (B : BousfieldData A)
    {f g : A.C2.Obj} (hf : IsFLoc B f) (hg : IsFLoc B g) :
    IsBijective (fun φ : A.C2.Hom f g => A.eval0.map φ) := by
  obtain ⟨H, H'⟩ := coh_vanish A B hf.1 hg.2
  obtain ⟨inj, surj⟩ := exact_bijective A.triC2 (A.coh_tri_dist f) H H'
  constructor
  · intro h k e
    apply inj
    apply adj_inj A.adj0
    dsimp only at e ⊢
    rw [← A.adj0.counit_nat, adj_back, ← A.adj0.counit_nat, adj_back, e]
  · intro k
    obtain ⟨h, hh⟩ := surj (A.C2.comp (A.lkan0.map k) (A.adj0.counit g))
    have e := congrArg (fun l => A.C.comp (A.adj0.unit (A.eval0.obj f)) (A.eval0.map l)) hh
    dsimp only at e
    rw [← A.adj0.counit_nat, adj_back, adj_back] at e
    exact ⟨h, e⟩

end OMA.P_mo_315479

open OMA.P_mo_315479

theorem OMA.solution : type_of% @OMA.S_mo_315479.main := by
  intro D B
  refine ⟨fun f g hf hg => eval_bijective D B hf hg, ?_, ?_⟩
  · intro f g hf hg
    obtain ⟨inj, surj⟩ := eval_bijective D B hf hg
    constructor
    · intro x y e
      apply inj
      exact congrArg ArrHom.src e
    · intro a
      obtain ⟨x, hx⟩ := surj a.src
      have H := hg.2 _ hf.1
      have H' := shift_vanish D.triC (hg.2 _ (B.acyclic_unshift _ hf.1))
      obtain ⟨inj', _⟩ := exact_bijective D.triC (D.incoh_tri_dist f) H H'
      have ht : D.eval1.map x = a.tgt := by
        apply inj'
        dsimp only at hx ⊢
        rw [D.diaMap_comm, hx, a.sq]
      refine ⟨x, ?_⟩
      cases a
      dsimp only [diaMap] at hx ht ⊢
      subst_vars
      rfl
  · intro X
    obtain ⟨f, h1, h2, h3⟩ := B.has_localization X
    exact ⟨f, ⟨h1, h2⟩, h3⟩

import OMAStatements.S_mo_315479

namespace OMA.S_mo_315479

universe u

private theorem add_zero (C : PreaddCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f (C.zero X Y) = f := by
  rw [C.add_comm, C.zero_add]

private theorem add_neg_cancel (C : PreaddCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f (C.neg f) = C.zero X Y := by
  rw [C.add_comm, C.neg_add_cancel]

private theorem add_left_cancel (C : PreaddCat.{u}) {X Y : C.Obj} {a b c : C.Hom X Y}
    (h : C.add a b = C.add a c) : b = c := by
  calc
    b = C.add (C.zero X Y) b := (C.zero_add b).symm
    _ = C.add (C.add (C.neg a) a) b := by rw [C.neg_add_cancel]
    _ = C.add (C.neg a) (C.add a b) := C.add_assoc _ _ _
    _ = C.add (C.neg a) (C.add a c) := by rw [h]
    _ = C.add (C.add (C.neg a) a) c := (C.add_assoc _ _ _).symm
    _ = C.add (C.zero X Y) c := by rw [C.neg_add_cancel]
    _ = c := C.zero_add c

private theorem sub_eq_zero_iff (C : PreaddCat.{u}) {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.add f (C.neg g) = C.zero X Y) : f = g := by
  calc
    f = C.add f (C.zero X Y) := (add_zero C f).symm
    _ = C.add f (C.add (C.neg g) g) := by rw [C.neg_add_cancel]
    _ = C.add (C.add f (C.neg g)) g := (C.add_assoc _ _ _).symm
    _ = C.add (C.zero X Y) g := by rw [h]
    _ = g := C.zero_add g

private theorem comp_zero (C : PreaddCat.{u}) {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.zero Y Z) = C.zero X Z := by
  have h : C.add (C.comp f (C.zero Y Z)) (C.comp f (C.zero Y Z)) =
      C.add (C.comp f (C.zero Y Z)) (C.zero X Z) := by
    rw [← C.comp_add, C.zero_add, add_zero]
  exact add_left_cancel C h

private theorem zero_comp (C : PreaddCat.{u}) {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp (C.zero X Y) g = C.zero X Z := by
  have h : C.add (C.comp (C.zero X Y) g) (C.comp (C.zero X Y) g) =
      C.add (C.comp (C.zero X Y) g) (C.zero X Z) := by
    rw [← C.add_comp, C.zero_add, add_zero]
  exact add_left_cancel C h

private theorem comp_neg (C : PreaddCat.{u}) {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp f (C.neg g) = C.neg (C.comp f g) := by
  have h : C.add (C.comp f g) (C.comp f (C.neg g)) =
      C.add (C.comp f g) (C.neg (C.comp f g)) := by
    rw [← C.comp_add, add_neg_cancel, comp_zero, add_neg_cancel]
  exact add_left_cancel C h

private theorem map_zero {C D : PreaddCat.{u}} (F : AddFunctor C D) (X Y : C.Obj) :
    F.map (C.zero X Y) = D.zero (F.obj X) (F.obj Y) := by
  have h : D.add (F.map (C.zero X Y)) (F.map (C.zero X Y)) =
      D.add (F.map (C.zero X Y)) (D.zero (F.obj X) (F.obj Y)) := by
    rw [← F.map_add, C.zero_add, add_zero]
  exact add_left_cancel D h

private def adjToRight {C D : PreaddCat.{u}} {L : AddFunctor C D} {R : AddFunctor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (h : D.Hom (L.obj X) Y) :
    C.Hom X (R.obj Y) :=
  C.comp (adj.unit X) (R.map h)

private def adjToLeft {C D : PreaddCat.{u}} {L : AddFunctor C D} {R : AddFunctor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (k : C.Hom X (R.obj Y)) :
    D.Hom (L.obj X) Y :=
  D.comp (L.map k) (adj.counit Y)

private theorem adjToLeft_toRight {C D : PreaddCat.{u}} {L : AddFunctor C D} {R : AddFunctor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (h : D.Hom (L.obj X) Y) :
    adjToLeft adj (adjToRight adj h) = h := by
  unfold adjToLeft adjToRight
  rw [L.map_comp, D.comp_assoc, adj.counit_nat, ← D.comp_assoc, adj.left_tri, D.id_comp]

private theorem adjToRight_toLeft {C D : PreaddCat.{u}} {L : AddFunctor C D} {R : AddFunctor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (k : C.Hom X (R.obj Y)) :
    adjToRight adj (adjToLeft adj k) = k := by
  unfold adjToRight adjToLeft
  rw [R.map_comp, ← C.comp_assoc, ← adj.unit_nat, C.comp_assoc, adj.right_tri, C.comp_id]

private theorem adjToLeft_zero {C D : PreaddCat.{u}} {L : AddFunctor C D} {R : AddFunctor D C}
    (adj : Adjunction L R) (X : C.Obj) (Y : D.Obj) :
    adjToLeft adj (C.zero X (R.obj Y)) = D.zero (L.obj X) Y := by
  unfold adjToLeft
  rw [map_zero, zero_comp]

private theorem adjToRight_zero {C D : PreaddCat.{u}} {L : AddFunctor C D} {R : AddFunctor D C}
    (adj : Adjunction L R) (X : C.Obj) (Y : D.Obj) :
    adjToRight adj (D.zero (L.obj X) Y) = C.zero X (R.obj Y) := by
  unfold adjToRight
  rw [map_zero, comp_zero]

private theorem adj_hom_zero_of_right_zero {C D : PreaddCat.{u}}
    {L : AddFunctor C D} {R : AddFunctor D C} (adj : Adjunction L R)
    {X : C.Obj} {Y : D.Obj}
    (hzero : ∀ k : C.Hom X (R.obj Y), k = C.zero X (R.obj Y))
    (h : D.Hom (L.obj X) Y) : h = D.zero (L.obj X) Y := by
  have hk : adjToRight adj h = C.zero X (R.obj Y) := hzero (adjToRight adj h)
  calc
    h = adjToLeft adj (adjToRight adj h) := (adjToLeft_toRight adj h).symm
    _ = adjToLeft adj (C.zero X (R.obj Y)) := by rw [hk]
    _ = D.zero (L.obj X) Y := adjToLeft_zero adj X Y

private theorem adj_hom_zero_of_left_zero {C D : PreaddCat.{u}}
    {L : AddFunctor C D} {R : AddFunctor D C} (adj : Adjunction L R)
    {X : C.Obj} {Y : D.Obj}
    (hzero : ∀ h : D.Hom (L.obj X) Y, h = D.zero (L.obj X) Y)
    (k : C.Hom X (R.obj Y)) : k = C.zero X (R.obj Y) := by
  have hh : adjToLeft adj k = D.zero (L.obj X) Y := hzero (adjToLeft adj k)
  calc
    k = adjToRight adj (adjToLeft adj k) := (adjToRight_toLeft adj k).symm
    _ = adjToRight adj (D.zero (L.obj X) Y) := by rw [hh]
    _ = C.zero X (R.obj Y) := adjToRight_zero adj X Y

private theorem eval0_map_eq_adjToRight (D : ArrowDerivatorData.{u})
    {f g : D.C2.Obj} (φ : D.C2.Hom f g) :
    D.eval0.map φ = adjToRight D.adj0 (D.C2.comp (D.adj0.counit f) φ) := by
  unfold adjToRight
  rw [D.eval0.map_comp, ← D.C.comp_assoc, D.adj0.right_tri, D.C.id_comp]

private theorem hom_lkan1_zero (D : ArrowDerivatorData.{u}) (B : BousfieldData D)
    {U : D.C.Obj} {g : D.C2.Obj} (hU : B.IsAcyclic U) (hg : IsLocal B (D.eval1.obj g))
    (h : D.C2.Hom (D.lkan1.obj U) g) : h = D.C2.zero (D.lkan1.obj U) g :=
  adj_hom_zero_of_right_zero D.adj1 (fun k => hg U hU k) h

private theorem hom_shift_zero (D : ArrowDerivatorData.{u}) (B : BousfieldData D)
    {U Z : D.C.Obj} (hU : B.IsAcyclic U) (hZ : IsLocal B Z)
    (k : D.C.Hom U (D.triC.shift.obj Z)) : k = D.C.zero U (D.triC.shift.obj Z) :=
  adj_hom_zero_of_left_zero D.triC.unshift_adj
    (fun h => hZ (D.triC.unshift.obj U) (B.acyclic_unshift U hU) h) k

private theorem hom_lkan1_shift_zero (D : ArrowDerivatorData.{u}) (B : BousfieldData D)
    {U : D.C.Obj} {g : D.C2.Obj} (hU : B.IsAcyclic U) (hg : IsLocal B (D.eval1.obj g))
    (h : D.C2.Hom (D.lkan1.obj U) (D.triC2.shift.obj g)) :
    h = D.C2.zero (D.lkan1.obj U) (D.triC2.shift.obj g) := by
  refine adj_hom_zero_of_right_zero D.adj1 ?_ h
  intro k
  let e := D.eval1_shift g
  have hcomp : D.C.comp k e.hom = D.C.zero U (D.triC.shift.obj (D.eval1.obj g)) :=
    hom_shift_zero D B hU hg (D.C.comp k e.hom)
  calc
    k = D.C.comp k (D.C.id (D.eval1.obj (D.triC2.shift.obj g))) := (D.C.comp_id k).symm
    _ = D.C.comp k (D.C.comp e.hom e.inv) := by rw [e.hom_inv]
    _ = D.C.comp (D.C.comp k e.hom) e.inv := (D.C.comp_assoc k e.hom e.inv).symm
    _ = D.C.comp (D.C.zero U (D.triC.shift.obj (D.eval1.obj g))) e.inv := by rw [hcomp]
    _ = D.C.zero U (D.eval1.obj (D.triC2.shift.obj g)) := zero_comp D.C e.inv

private theorem eval0_bijective (D : ArrowDerivatorData.{u}) (B : BousfieldData D)
    (f g : D.C2.Obj) (hf : IsFLoc B f) (hg : IsFLoc B g) :
    IsBijective (fun φ : D.C2.Hom f g => D.eval0.map φ) := by
  constructor
  · intro φ₁ φ₂ heq
    dsimp only at heq
    have hR : adjToRight D.adj0 (D.C2.comp (D.adj0.counit f) φ₁) =
        adjToRight D.adj0 (D.C2.comp (D.adj0.counit f) φ₂) := by
      rw [← eval0_map_eq_adjToRight, ← eval0_map_eq_adjToRight, heq]
    have hcomp : D.C2.comp (D.adj0.counit f) φ₁ = D.C2.comp (D.adj0.counit f) φ₂ := by
      calc
        D.C2.comp (D.adj0.counit f) φ₁
            = adjToLeft D.adj0 (adjToRight D.adj0 (D.C2.comp (D.adj0.counit f) φ₁)) :=
              (adjToLeft_toRight D.adj0 _).symm
        _ = adjToLeft D.adj0 (adjToRight D.adj0 (D.C2.comp (D.adj0.counit f) φ₂)) := by rw [hR]
        _ = D.C2.comp (D.adj0.counit f) φ₂ := adjToLeft_toRight D.adj0 _
    let δ : D.C2.Hom f g := D.C2.add φ₁ (D.C2.neg φ₂)
    have hδ : D.C2.comp (D.adj0.counit f) δ = D.C2.zero (D.lkan0.obj (D.eval0.obj f)) g := by
      dsimp [δ]
      rw [D.C2.comp_add, comp_neg, hcomp, add_neg_cancel]
    rcases (D.triC2.hom_exact_mid (D.coh_tri_dist f) g δ).mp hδ with ⟨k, hk⟩
    have hk0 : k = D.C2.zero (D.lkan1.obj (D.cofib f)) g :=
      hom_lkan1_zero D B hf.1 hg.2 k
    have hδ0 : δ = D.C2.zero f g := by
      rw [← hk, hk0, comp_zero]
    exact sub_eq_zero_iff D.C2 hδ0
  · intro α
    let k : D.C2.Hom (D.lkan0.obj (D.eval0.obj f)) g := adjToLeft D.adj0 α
    have hconn : D.C2.comp (D.coh_tri_conn f) (D.triC2.shift.map k) =
        D.C2.zero (D.lkan1.obj (D.cofib f)) (D.triC2.shift.obj g) :=
      hom_lkan1_shift_zero D B hf.1 hg.2 _
    rcases (D.triC2.hom_exact_left (D.coh_tri_dist f) g k).mpr hconn with ⟨φ, hφ⟩
    refine ⟨φ, ?_⟩
    dsimp only
    rw [eval0_map_eq_adjToRight, hφ]
    exact adjToRight_toLeft D.adj0 α

private theorem diaMap_bijective (D : ArrowDerivatorData.{u}) (B : BousfieldData D)
    (f g : D.C2.Obj) (hf : IsFLoc B f) (hg : IsFLoc B g) :
    IsBijective (fun φ : D.C2.Hom f g => diaMap D φ) := by
  have heval0 := eval0_bijective D B f g hf hg
  constructor
  · intro φ₁ φ₂ heq
    exact heval0.1 φ₁ φ₂ (congrArg ArrHom.src heq)
  · intro sq
    rcases sq with ⟨s, t, hsq⟩
    rcases heval0.2 s with ⟨φ, hsrc⟩
    dsimp only at hsrc
    have hcomp : D.C.comp (D.diaObj f) (D.eval1.map φ) = D.C.comp (D.diaObj f) t := by
      rw [D.diaMap_comm φ, hsrc, ← hsq]
    let δ : D.C.Hom (D.eval1.obj f) (D.eval1.obj g) := D.C.add (D.eval1.map φ) (D.C.neg t)
    have hδ : D.C.comp (D.diaObj f) δ = D.C.zero (D.eval0.obj f) (D.eval1.obj g) := by
      dsimp [δ]
      rw [D.C.comp_add, comp_neg, hcomp, add_neg_cancel]
    rcases (D.triC.hom_exact_mid (D.incoh_tri_dist f) (D.eval1.obj g) δ).mp hδ with ⟨k, hk⟩
    have hk0 : k = D.C.zero (D.cofib f) (D.eval1.obj g) := hg.2 (D.cofib f) hf.1 k
    have htgt : D.eval1.map φ = t := by
      apply sub_eq_zero_iff D.C
      change δ = D.C.zero (D.eval1.obj f) (D.eval1.obj g)
      rw [← hk, hk0, comp_zero]
    refine ⟨φ, ?_⟩
    dsimp [diaMap]
    subst hsrc
    subst htgt
    rfl

end OMA.S_mo_315479

theorem OMA.solution : type_of% @OMA.S_mo_315479.main := by
  intro D B
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.S_mo_315479.eval0_bijective D B
  · exact OMA.S_mo_315479.diaMap_bijective D B
  · intro X
    rcases B.has_localization X with ⟨f, h1, h2, h3⟩
    exact ⟨f, ⟨h1, h2⟩, h3⟩

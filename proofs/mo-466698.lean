import OMAStatements.S_mo_466698
import Mathlib.CategoryTheory.SingleObj

open OMA.S_mo_466698 CategoryTheory

namespace OMA.P_mo_466698

def lift (D : EdgeSymDoubleCat) (C : Cat.{0, 0})
    (F : edgeFunctor.obj D ⥤ C) : ESDoubleFunctor D (sqDoubleCat C) where
  obj := F.obj
  mapV := F.map
  mapH f := F.map (D.edgeIso.symm f)
  mapCell _ := PUnit.unit
  mapV_id := F.map_id
  mapV_comp := F.map_comp
  mapH_id a := by
    have h : D.edgeIso.symm (D.hCat.id a) = D.vCat.id a := by
      rw [← D.edgeIso_id, Equiv.symm_apply_apply]
    rw [h]
    exact F.map_id a
  mapH_comp f g := by
    have h : D.edgeIso.symm (D.hCat.comp f g) =
        D.vCat.comp (D.edgeIso.symm f) (D.edgeIso.symm g) := by
      apply D.edgeIso.injective
      rw [Equiv.apply_symm_apply, D.edgeIso_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    rw [h]
    exact F.map_comp _ _
  mapCell_vid _ := HEq.rfl
  mapCell_vcomp _ _ := HEq.rfl
  mapCell_hid _ := HEq.rfl
  mapCell_hcomp _ _ := HEq.rfl
  map_edgeIso u := by
    change F.map (D.edgeIso.symm (D.edgeIso u)) = F.map u
    rw [Equiv.symm_apply_apply]

theorem lift_forget (D : EdgeSymDoubleCat) (C : Cat.{0, 0})
    (G : ESDoubleFunctor D (sqDoubleCat C)) :
    lift D C G.toVFunctor = G := by
  cases G with
  | mk G h =>
    cases G with
    | mk obj mapV mapH mapCell hv hc hh hhc hcv hcc hch hchc =>
      have eh : @mapH = (fun {a b : D.Obj} (f : @D.hCat.Hom a b) => mapV (D.edgeIso.symm f)) := by
        funext a b f
        have he := h (D.edgeIso.symm f)
        change mapH (D.edgeIso (D.edgeIso.symm f)) = mapV (D.edgeIso.symm f) at he
        rwa [Equiv.apply_symm_apply] at he
      subst mapH
      have ec : @mapCell = (fun {a b c d f g u v} _ => PUnit.unit) := by
        funext a b c d f g u v x
        change (mapCell x : PUnit) = PUnit.unit
        exact @Subsingleton.elim PUnit inferInstance _ _
      subst mapCell
      rfl

def equivHom (D : EdgeSymDoubleCat) (C : Cat.{0, 0}) :
    (edgeFunctor.obj D ⟶ C) ≃ (D ⟶ sqFunctor.obj C) where
  toFun F := lift D C F.toFunctor
  invFun G := ⟨G.toVFunctor⟩
  left_inv F := by cases F; rfl
  right_inv G := lift_forget D C G

theorem injectForget (D : EdgeSymDoubleCat) (C : Cat.{0, 0})
    (G H : D ⟶ sqFunctor.obj C)
    (e : G.toVFunctor = H.toVFunctor) : G = H := by
  exact (lift_forget D C G).symm.trans ((congrArg (lift D C) e).trans (lift_forget D C H))

def testCat : Category.{0, 0} Unit where
  Hom _ _ := Nat
  id _ := 0
  comp a b := a + b
  id_comp := Nat.zero_add
  comp_id := Nat.add_zero
  assoc := Nat.add_assoc

theorem noMap : ∃ (C : Cat.{0, 0}),
      ¬ ∃ (Φ : sqDoubleCat C ⟶ comSqDoubleCat C),
        Φ.toVFunctor = 𝟭 C := by
  let C : Cat.{0, 0} := @Cat.of Unit testCat
  refine ⟨C, ?_⟩
  rintro ⟨Φ, h⟩
  let x : C := ()
  have hv (n : Nat) : (Φ.mapV (a := x) (b := x) n : Nat) = n := by
    exact congrArg (fun F : C ⥤ C => (F.map (n : x ⟶ x) : Nat)) h
  have hh (n : Nat) : (Φ.mapH (a := x) (b := x) n : Nat) = n := by
    have he := Φ.map_edgeIso (a := x) (b := x) n
    change (Φ.mapH (a := x) (b := x) n : Nat) = Φ.mapV (a := x) (b := x) n at he
    exact he.trans (hv n)
  have e := Φ.mapCell (a := x) (b := x) (c := x) (d := x)
    (f := (0 : Nat)) (g := (1 : Nat)) (u := (0 : Nat)) (v := (0 : Nat)) PUnit.unit
  have he := e.down
  change Nat.add (Φ.mapH (a := x) (b := x) (0 : Nat)) (Φ.mapV (a := x) (b := x) (0 : Nat)) =
    Nat.add (Φ.mapV (a := x) (b := x) (0 : Nat)) (Φ.mapH (a := x) (b := x) (1 : Nat)) at he
  have h0 := hv 0
  have h1 := hh 0
  have h2 := hh 1
  have hleft := congrArg₂ Nat.add h1 h0
  have hright := congrArg₂ Nat.add h0 h2
  have hf : (0 : Nat) = 1 := hleft.symm.trans (he.trans hright)
  exact Nat.zero_ne_one hf

end OMA.P_mo_466698

open OMA.P_mo_466698

theorem OMA.solution : type_of% @OMA.S_mo_466698.main := by
  refine ⟨?_, ?_, noMap⟩
  · refine ⟨Adjunction.mkOfHomEquiv {
      homEquiv := equivHom
      homEquiv_naturality_left_symm := ?_
      homEquiv_naturality_right := ?_ }⟩
    · intros
      rfl
    · intros
      apply injectForget
      rfl
  · intro D C F
    refine ⟨{ default := ⟨lift D C F, rfl⟩, uniq := ?_ }⟩
    intro G
    apply Subtype.ext
    apply injectForget
    exact G.property

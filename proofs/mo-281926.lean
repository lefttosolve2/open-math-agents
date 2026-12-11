import OMAStatements.S_mo_281926

namespace OMA.P_mo_281926

open OMA.S_mo_281926

universe u

section MonoidalLemmas

variable (C : SymmMonCat.{u})

private lemma cancel_right {X Y Z : C.Obj} {f g : C.Hom X Y} (h : C.Hom Y Z) (hinv : C.Hom Z Y)
    (hh : C.comp h hinv = C.id Y) (heq : C.comp f h = C.comp g h) : f = g := by
  calc f = C.comp f (C.id Y) := (C.comp_id f).symm
    _ = C.comp f (C.comp h hinv) := by rw [hh]
    _ = C.comp (C.comp f h) hinv := (C.comp_assoc f h hinv).symm
    _ = C.comp (C.comp g h) hinv := by rw [heq]
    _ = C.comp g (C.comp h hinv) := C.comp_assoc g h hinv
    _ = C.comp g (C.id Y) := by rw [hh]
    _ = g := C.comp_id g

private lemma cancel_left {X Y Z : C.Obj} {f g : C.Hom Y Z} (h : C.Hom X Y) (hinv : C.Hom Y X)
    (hh : C.comp hinv h = C.id Y) (heq : C.comp h f = C.comp h g) : f = g := by
  calc f = C.comp (C.id Y) f := (C.id_comp f).symm
    _ = C.comp (C.comp hinv h) f := by rw [hh]
    _ = C.comp hinv (C.comp h f) := C.comp_assoc hinv h f
    _ = C.comp hinv (C.comp h g) := by rw [heq]
    _ = C.comp (C.comp hinv h) g := (C.comp_assoc hinv h g).symm
    _ = C.comp (C.id Y) g := by rw [hh]
    _ = g := C.id_comp g

private lemma assocInv_nat {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) (h : C.Hom X₃ Y₃) :
    C.comp (C.tensorHom f (C.tensorHom g h)) (C.assocInv Y₁ Y₂ Y₃) =
      C.comp (C.assocInv X₁ X₂ X₃) (C.tensorHom (C.tensorHom f g) h) := by
  apply cancel_left C (C.assoc X₁ X₂ X₃) (C.assocInv X₁ X₂ X₃) (C.inv_assoc _ _ _)
  rw [← C.comp_assoc, ← C.assoc_nat, C.comp_assoc, C.assoc_inv, C.comp_id,
    ← C.comp_assoc, C.assoc_inv, C.id_comp]

private lemma rightUnitorInv_nat {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.rightUnitorInv Y) = C.comp (C.rightUnitorInv X) (C.tensorHom f (C.id C.unit)) := by
  apply cancel_right C (C.rightUnitor Y) (C.rightUnitorInv Y) (C.rightUnitor_inv _)
  rw [C.comp_assoc, C.inv_rightUnitor, C.comp_id, C.comp_assoc, C.rightUnitor_nat,
    ← C.comp_assoc, C.inv_rightUnitor, C.id_comp]

private lemma tensor_left_unit_inj {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.tensorHom (C.id C.unit) f = C.tensorHom (C.id C.unit) g) : f = g := by
  calc f = C.comp (C.id X) f := (C.id_comp f).symm
    _ = C.comp (C.comp (C.leftUnitorInv X) (C.leftUnitor X)) f := by rw [C.inv_leftUnitor]
    _ = C.comp (C.leftUnitorInv X) (C.comp (C.leftUnitor X) f) := C.comp_assoc _ _ _
    _ = C.comp (C.leftUnitorInv X) (C.comp (C.tensorHom (C.id C.unit) f) (C.leftUnitor Y)) := by
      rw [C.leftUnitor_nat]
    _ = C.comp (C.leftUnitorInv X) (C.comp (C.tensorHom (C.id C.unit) g) (C.leftUnitor Y)) := by
      rw [h]
    _ = C.comp (C.leftUnitorInv X) (C.comp (C.leftUnitor X) g) := by rw [C.leftUnitor_nat]
    _ = C.comp (C.comp (C.leftUnitorInv X) (C.leftUnitor X)) g := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.id X) g := by rw [C.inv_leftUnitor]
    _ = g := C.id_comp g

private lemma tensor_right_unit_inj {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.tensorHom f (C.id C.unit) = C.tensorHom g (C.id C.unit)) : f = g := by
  calc f = C.comp (C.id X) f := (C.id_comp f).symm
    _ = C.comp (C.comp (C.rightUnitorInv X) (C.rightUnitor X)) f := by rw [C.inv_rightUnitor]
    _ = C.comp (C.rightUnitorInv X) (C.comp (C.rightUnitor X) f) := C.comp_assoc _ _ _
    _ = C.comp (C.rightUnitorInv X) (C.comp (C.tensorHom f (C.id C.unit)) (C.rightUnitor Y)) := by
      rw [C.rightUnitor_nat]
    _ = C.comp (C.rightUnitorInv X) (C.comp (C.tensorHom g (C.id C.unit)) (C.rightUnitor Y)) := by
      rw [h]
    _ = C.comp (C.rightUnitorInv X) (C.comp (C.rightUnitor X) g) := by rw [C.rightUnitor_nat]
    _ = C.comp (C.comp (C.rightUnitorInv X) (C.rightUnitor X)) g := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.id X) g := by rw [C.inv_rightUnitor]
    _ = g := C.id_comp g

private lemma leftUnitor_tensor (X Y : C.Obj) :
    C.comp (C.assoc C.unit X Y) (C.leftUnitor (C.tensorObj X Y)) =
      C.tensorHom (C.leftUnitor X) (C.id Y) := by
  apply tensor_left_unit_inj C
  apply cancel_left C
    (C.comp (C.tensorHom (C.assoc C.unit C.unit X) (C.id Y))
      (C.assoc C.unit (C.tensorObj C.unit X) Y))
    (C.comp (C.assocInv C.unit (C.tensorObj C.unit X) Y)
      (C.tensorHom (C.assocInv C.unit C.unit X) (C.id Y)))
    (by
      rw [C.comp_assoc, ← C.comp_assoc (C.tensorHom (C.assocInv _ _ _) _),
        C.tensor_comp, C.inv_assoc, C.id_comp, C.tensor_id, C.id_comp, C.inv_assoc])
  have hp := C.pentagon C.unit C.unit X Y
  calc C.comp (C.comp (C.tensorHom (C.assoc C.unit C.unit X) (C.id Y))
        (C.assoc C.unit (C.tensorObj C.unit X) Y))
        (C.tensorHom (C.id C.unit)
          (C.comp (C.assoc C.unit X Y) (C.leftUnitor (C.tensorObj X Y))))
      = C.comp (C.comp (C.tensorHom (C.assoc C.unit C.unit X) (C.id Y))
          (C.comp (C.assoc C.unit (C.tensorObj C.unit X) Y)
            (C.tensorHom (C.id C.unit) (C.assoc C.unit X Y))))
          (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj X Y))) := by
        rw [← C.id_comp (C.id C.unit), ← C.tensor_comp, C.id_comp, C.comp_assoc, C.comp_assoc,
          C.comp_assoc]
    _ = C.comp (C.comp (C.assoc (C.tensorObj C.unit C.unit) X Y)
          (C.assoc C.unit C.unit (C.tensorObj X Y)))
          (C.tensorHom (C.id C.unit) (C.leftUnitor (C.tensorObj X Y))) := by rw [hp]
    _ = C.comp (C.assoc (C.tensorObj C.unit C.unit) X Y)
          (C.tensorHom (C.rightUnitor C.unit) (C.id (C.tensorObj X Y))) := by
        rw [C.comp_assoc, C.triangle C.unit (C.tensorObj X Y)]
    _ = C.comp (C.tensorHom (C.tensorHom (C.rightUnitor C.unit) (C.id X)) (C.id Y))
          (C.assoc C.unit X Y) := by
        rw [← C.tensor_id X Y, C.assoc_nat]
    _ = C.comp (C.tensorHom (C.assoc C.unit C.unit X) (C.id Y))
          (C.comp (C.tensorHom (C.tensorHom (C.id C.unit) (C.leftUnitor X)) (C.id Y))
            (C.assoc C.unit X Y)) := by
        rw [← C.triangle C.unit X, ← C.id_comp (C.id Y), ← C.tensor_comp, C.id_comp, C.comp_assoc]
    _ = C.comp (C.comp (C.tensorHom (C.assoc C.unit C.unit X) (C.id Y))
          (C.assoc C.unit (C.tensorObj C.unit X) Y))
          (C.tensorHom (C.id C.unit) (C.tensorHom (C.leftUnitor X) (C.id Y))) := by
        rw [C.assoc_nat, C.comp_assoc]

private lemma rightUnitor_tensor (X Y : C.Obj) :
    C.comp (C.assoc X Y C.unit) (C.tensorHom (C.id X) (C.rightUnitor Y)) =
      C.rightUnitor (C.tensorObj X Y) := by
  apply tensor_right_unit_inj C
  apply cancel_right C (C.assoc X Y C.unit) (C.assocInv X Y C.unit) (C.assoc_inv _ _ _)
  have hp := C.pentagon X Y C.unit C.unit
  calc C.comp (C.tensorHom
        (C.comp (C.assoc X Y C.unit) (C.tensorHom (C.id X) (C.rightUnitor Y))) (C.id C.unit))
        (C.assoc X Y C.unit)
      = C.comp (C.tensorHom (C.assoc X Y C.unit) (C.id C.unit))
          (C.comp (C.tensorHom (C.tensorHom (C.id X) (C.rightUnitor Y)) (C.id C.unit))
            (C.assoc X Y C.unit)) := by
        rw [← C.id_comp (C.id C.unit), ← C.tensor_comp, C.id_comp, C.comp_assoc]
    _ = C.comp (C.tensorHom (C.assoc X Y C.unit) (C.id C.unit))
          (C.comp (C.assoc X (C.tensorObj Y C.unit) C.unit)
            (C.tensorHom (C.id X) (C.tensorHom (C.rightUnitor Y) (C.id C.unit)))) := by
        rw [C.assoc_nat]
    _ = C.comp (C.comp (C.tensorHom (C.assoc X Y C.unit) (C.id C.unit))
          (C.comp (C.assoc X (C.tensorObj Y C.unit) C.unit)
            (C.tensorHom (C.id X) (C.assoc Y C.unit C.unit))))
          (C.tensorHom (C.id X) (C.tensorHom (C.id Y) (C.leftUnitor C.unit))) := by
        rw [← C.triangle Y C.unit, ← C.id_comp (C.id X), ← C.tensor_comp, C.id_comp]
        simp only [C.comp_assoc]
    _ = C.comp (C.comp (C.assoc (C.tensorObj X Y) C.unit C.unit)
          (C.assoc X Y (C.tensorObj C.unit C.unit)))
          (C.tensorHom (C.id X) (C.tensorHom (C.id Y) (C.leftUnitor C.unit))) := by rw [hp]
    _ = C.comp (C.assoc (C.tensorObj X Y) C.unit C.unit)
          (C.comp (C.tensorHom (C.tensorHom (C.id X) (C.id Y)) (C.leftUnitor C.unit))
            (C.assoc X Y C.unit)) := by
        rw [C.comp_assoc, ← C.assoc_nat]
    _ = C.comp (C.tensorHom (C.rightUnitor (C.tensorObj X Y)) (C.id C.unit))
          (C.assoc X Y C.unit) := by
        rw [C.tensor_id, ← C.comp_assoc, C.triangle (C.tensorObj X Y) C.unit]

private lemma leftUnitor_unit_eq_rightUnitor_unit :
    C.leftUnitor C.unit = C.rightUnitor C.unit := by
  apply tensor_right_unit_inj C
  have h1 : C.tensorHom (C.id C.unit) (C.leftUnitor C.unit) =
      C.leftUnitor (C.tensorObj C.unit C.unit) := by
    apply cancel_right C (C.leftUnitor C.unit) (C.leftUnitorInv C.unit) (C.leftUnitor_inv _)
    exact C.leftUnitor_nat (C.leftUnitor C.unit)
  calc C.tensorHom (C.leftUnitor C.unit) (C.id C.unit)
      = C.comp (C.assoc C.unit C.unit C.unit) (C.leftUnitor (C.tensorObj C.unit C.unit)) :=
        (leftUnitor_tensor C C.unit C.unit).symm
    _ = C.comp (C.assoc C.unit C.unit C.unit)
          (C.tensorHom (C.id C.unit) (C.leftUnitor C.unit)) := by rw [h1]
    _ = C.tensorHom (C.rightUnitor C.unit) (C.id C.unit) := C.triangle C.unit C.unit

private lemma rightUnitorInv_assoc (X Y : C.Obj) :
    C.comp (C.tensorHom (C.rightUnitorInv X) (C.id Y)) (C.assoc X C.unit Y) =
      C.tensorHom (C.id X) (C.leftUnitorInv Y) := by
  apply cancel_right C (C.tensorHom (C.id X) (C.leftUnitor Y))
    (C.tensorHom (C.id X) (C.leftUnitorInv Y))
    (by rw [C.tensor_comp, C.id_comp, C.leftUnitor_inv, C.tensor_id])
  rw [C.comp_assoc, C.triangle X Y, C.tensor_comp, C.inv_rightUnitor, C.id_comp,
    C.tensor_comp, C.id_comp, C.inv_leftUnitor]

private lemma assocInv_rightUnitor_tensor (X Y : C.Obj) :
    C.comp (C.assocInv X Y C.unit) (C.rightUnitor (C.tensorObj X Y)) =
      C.tensorHom (C.id X) (C.rightUnitor Y) := by
  rw [← rightUnitor_tensor C X Y, ← C.comp_assoc, C.inv_assoc, C.id_comp]

private lemma pentagon_inv (W X Y Z : C.Obj) :
    C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z)) (C.assoc (C.tensorObj W X) Y Z) =
      C.comp (C.assoc W (C.tensorObj X Y) Z)
        (C.comp (C.tensorHom (C.id W) (C.assoc X Y Z)) (C.assocInv W X (C.tensorObj Y Z))) := by
  apply cancel_right C (C.assoc W X (C.tensorObj Y Z)) (C.assocInv W X (C.tensorObj Y Z))
    (C.assoc_inv _ _ _)
  rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.inv_assoc, C.comp_id, ← C.pentagon W X Y Z,
    ← C.comp_assoc, C.tensor_comp, C.inv_assoc, C.id_comp, C.tensor_id, C.id_comp]

end MonoidalLemmas

section FrobeniusLemmas

variable (C : SymmMonCat.{u})

private lemma snake_left {X : C.Obj} (F : CommFrobeniusMonoid C X) :
    C.comp (C.rightUnitorInv X)
      (C.comp (C.tensorHom (C.id X) (frobCup F))
        (C.comp (C.assocInv X X X)
          (C.comp (C.tensorHom (frobCap F) (C.id X)) (C.leftUnitor X)))) = C.id X := by
  dsimp only [frobCup, frobCap]
  have h1 : C.tensorHom (C.id X) (C.comp F.eta F.comul) =
      C.comp (C.tensorHom (C.id X) F.eta) (C.tensorHom (C.id X) F.comul) := by
    rw [C.tensor_comp, C.id_comp]
  have h2 : C.tensorHom (C.comp F.mul F.eps) (C.id X) =
      C.comp (C.tensorHom F.mul (C.id X)) (C.tensorHom F.eps (C.id X)) := by
    rw [C.tensor_comp, C.id_comp]
  rw [h1, h2]
  calc C.comp (C.rightUnitorInv X)
        (C.comp (C.comp (C.tensorHom (C.id X) F.eta) (C.tensorHom (C.id X) F.comul))
          (C.comp (C.assocInv X X X)
            (C.comp (C.comp (C.tensorHom F.mul (C.id X)) (C.tensorHom F.eps (C.id X)))
              (C.leftUnitor X))))
      = C.comp (C.rightUnitorInv X)
          (C.comp (C.tensorHom (C.id X) F.eta)
            (C.comp (C.comp (C.tensorHom (C.id X) F.comul)
              (C.comp (C.assocInv X X X) (C.tensorHom F.mul (C.id X))))
              (C.comp (C.tensorHom F.eps (C.id X)) (C.leftUnitor X)))) := by
        simp only [C.comp_assoc]
    _ = C.comp (C.rightUnitorInv X)
          (C.comp (C.tensorHom (C.id X) F.eta)
            (C.comp (C.comp F.mul F.comul)
              (C.comp (C.tensorHom F.eps (C.id X)) (C.leftUnitor X)))) := by
        rw [F.frobenius_left]
    _ = C.comp (C.comp (C.rightUnitorInv X) (C.comp (C.tensorHom (C.id X) F.eta) F.mul))
          (C.comp F.comul (C.comp (C.tensorHom F.eps (C.id X)) (C.leftUnitor X))) := by
        simp only [C.comp_assoc]
    _ = C.comp (C.id X) (C.id X) := by rw [F.mul_right_unit, F.comul_left_counit]
    _ = C.id X := C.id_comp _

private lemma snake_right {X : C.Obj} (F : CommFrobeniusMonoid C X) :
    C.comp (C.leftUnitorInv X)
      (C.comp (C.tensorHom (frobCup F) (C.id X))
        (C.comp (C.assoc X X X)
          (C.comp (C.tensorHom (C.id X) (frobCap F)) (C.rightUnitor X)))) = C.id X := by
  dsimp only [frobCup, frobCap]
  have h1 : C.tensorHom (C.comp F.eta F.comul) (C.id X) =
      C.comp (C.tensorHom F.eta (C.id X)) (C.tensorHom F.comul (C.id X)) := by
    rw [C.tensor_comp, C.id_comp]
  have h2 : C.tensorHom (C.id X) (C.comp F.mul F.eps) =
      C.comp (C.tensorHom (C.id X) F.mul) (C.tensorHom (C.id X) F.eps) := by
    rw [C.tensor_comp, C.id_comp]
  rw [h1, h2]
  calc C.comp (C.leftUnitorInv X)
        (C.comp (C.comp (C.tensorHom F.eta (C.id X)) (C.tensorHom F.comul (C.id X)))
          (C.comp (C.assoc X X X)
            (C.comp (C.comp (C.tensorHom (C.id X) F.mul) (C.tensorHom (C.id X) F.eps))
              (C.rightUnitor X))))
      = C.comp (C.leftUnitorInv X)
          (C.comp (C.tensorHom F.eta (C.id X))
            (C.comp (C.comp (C.tensorHom F.comul (C.id X))
              (C.comp (C.assoc X X X) (C.tensorHom (C.id X) F.mul)))
              (C.comp (C.tensorHom (C.id X) F.eps) (C.rightUnitor X)))) := by
        simp only [C.comp_assoc]
    _ = C.comp (C.leftUnitorInv X)
          (C.comp (C.tensorHom F.eta (C.id X))
            (C.comp (C.comp F.mul F.comul)
              (C.comp (C.tensorHom (C.id X) F.eps) (C.rightUnitor X)))) := by
        rw [F.frobenius_right]
    _ = C.comp (C.comp (C.leftUnitorInv X) (C.comp (C.tensorHom F.eta (C.id X)) F.mul))
          (C.comp F.comul (C.comp (C.tensorHom (C.id X) F.eps) (C.rightUnitor X))) := by
        simp only [C.comp_assoc]
    _ = C.comp (C.id X) (C.id X) := by rw [F.mul_left_unit, F.comul_right_counit]
    _ = C.id X := C.id_comp _

private lemma frobCap_swap {X : C.Obj} (F : CommFrobeniusMonoid C X) :
    C.comp (C.swap X X) (frobCap F) = frobCap F := by
  dsimp only [frobCap]
  rw [← C.comp_assoc, F.mul_comm]

private lemma eq_of_cap_eq {X Y : C.Obj} (FX : CommFrobeniusMonoid C X) {h₁ h₂ : C.Hom Y X}
    (heq : C.comp (C.tensorHom h₁ (C.id X)) (frobCap FX) =
      C.comp (C.tensorHom h₂ (C.id X)) (frobCap FX)) : h₁ = h₂ := by
  have expand : ∀ h : C.Hom Y X,
      h = C.comp (C.rightUnitorInv Y)
        (C.comp (C.tensorHom (C.id Y) (frobCup FX))
          (C.comp (C.assocInv Y X X)
            (C.comp (C.tensorHom (C.comp (C.tensorHom h (C.id X)) (frobCap FX)) (C.id X))
              (C.leftUnitor X)))) := by
    intro h
    calc h = C.comp h (C.id X) := (C.comp_id h).symm
      _ = C.comp h
            (C.comp (C.rightUnitorInv X)
              (C.comp (C.tensorHom (C.id X) (frobCup FX))
                (C.comp (C.assocInv X X X)
                  (C.comp (C.tensorHom (frobCap FX) (C.id X)) (C.leftUnitor X))))) := by
          rw [snake_left C FX]
      _ = C.comp (C.rightUnitorInv Y)
            (C.comp (C.comp (C.tensorHom h (C.id C.unit)) (C.tensorHom (C.id X) (frobCup FX)))
              (C.comp (C.assocInv X X X)
                (C.comp (C.tensorHom (frobCap FX) (C.id X)) (C.leftUnitor X)))) := by
          rw [← C.comp_assoc, rightUnitorInv_nat C h]
          simp only [C.comp_assoc]
      _ = C.comp (C.rightUnitorInv Y)
            (C.comp (C.tensorHom (C.id Y) (frobCup FX))
              (C.comp (C.comp (C.tensorHom h (C.tensorHom (C.id X) (C.id X))) (C.assocInv X X X))
                (C.comp (C.tensorHom (frobCap FX) (C.id X)) (C.leftUnitor X)))) := by
          have hm : C.comp (C.tensorHom h (C.id C.unit)) (C.tensorHom (C.id X) (frobCup FX)) =
              C.comp (C.tensorHom (C.id Y) (frobCup FX))
                (C.tensorHom h (C.tensorHom (C.id X) (C.id X))) := by
            rw [C.tensor_id, C.tensor_comp, C.tensor_comp, C.comp_id, C.id_comp, C.id_comp,
              C.comp_id]
          rw [hm]
          simp only [C.comp_assoc]
      _ = C.comp (C.rightUnitorInv Y)
            (C.comp (C.tensorHom (C.id Y) (frobCup FX))
              (C.comp (C.assocInv Y X X)
                (C.comp (C.tensorHom (C.comp (C.tensorHom h (C.id X)) (frobCap FX)) (C.id X))
                  (C.leftUnitor X)))) := by
          rw [assocInv_nat C h (C.id X) (C.id X)]
          simp only [C.comp_assoc]
          rw [← C.comp_assoc (C.tensorHom (C.tensorHom h (C.id X)) (C.id X)),
            C.tensor_comp, C.id_comp]
  rw [expand h₁, expand h₂, heq]

private lemma cap_transpose {X Y : C.Obj}
    (FX : CommFrobeniusMonoid C X) (FY : CommFrobeniusMonoid C Y) (f : C.Hom X Y) :
    C.comp (C.tensorHom (frobTranspose FX FY f) (C.id X)) (frobCap FX) =
      C.comp (C.tensorHom (C.id Y) f) (frobCap FY) := by
  dsimp only [frobTranspose]
  have hsplit :
      C.tensorHom
        (C.comp (C.rightUnitorInv Y)
          (C.comp (C.tensorHom (C.id Y) (C.comp (frobCup FX) (C.tensorHom f (C.id X))))
            (C.comp (C.assocInv Y Y X)
              (C.comp (C.tensorHom (frobCap FY) (C.id X)) (C.leftUnitor X))))) (C.id X) =
      C.comp (C.tensorHom (C.rightUnitorInv Y) (C.id X))
        (C.comp (C.tensorHom (C.tensorHom (C.id Y)
            (C.comp (frobCup FX) (C.tensorHom f (C.id X)))) (C.id X))
          (C.comp (C.tensorHom (C.assocInv Y Y X) (C.id X))
            (C.comp (C.tensorHom (C.tensorHom (frobCap FY) (C.id X)) (C.id X))
              (C.tensorHom (C.leftUnitor X) (C.id X))))) := by
    simp only [C.tensor_comp, C.id_comp]
  rw [hsplit]
  simp only [C.comp_assoc]
  have hbot :
      C.comp (C.tensorHom (C.tensorHom (frobCap FY) (C.id X)) (C.id X))
        (C.comp (C.tensorHom (C.leftUnitor X) (C.id X)) (frobCap FX)) =
      C.comp (C.assoc (C.tensorObj Y Y) X X)
        (C.comp (C.tensorHom (C.id (C.tensorObj Y Y)) (frobCap FX))
          (C.comp (C.rightUnitor (C.tensorObj Y Y)) (frobCap FY))) := by
    rw [← leftUnitor_tensor C X X, C.comp_assoc, ← C.leftUnitor_nat,
      ← C.comp_assoc (C.tensorHom (C.tensorHom (frobCap FY) (C.id X)) (C.id X)),
      C.assoc_nat, C.tensor_id, C.comp_assoc,
      ← C.comp_assoc (C.tensorHom (frobCap FY) (C.id (C.tensorObj X X)))]
    have hswap_t :
        C.comp (C.tensorHom (frobCap FY) (C.id (C.tensorObj X X)))
          (C.tensorHom (C.id C.unit) (frobCap FX)) =
        C.comp (C.tensorHom (C.id (C.tensorObj Y Y)) (frobCap FX))
          (C.tensorHom (frobCap FY) (C.id C.unit)) := by
      rw [C.tensor_comp, C.tensor_comp, C.comp_id, C.id_comp, C.id_comp, C.comp_id]
    rw [hswap_t, C.comp_assoc, leftUnitor_unit_eq_rightUnitor_unit C, C.rightUnitor_nat]
  have hmid :
      C.comp (C.tensorHom (C.assocInv Y Y X) (C.id X))
        (C.comp (C.assoc (C.tensorObj Y Y) X X)
          (C.comp (C.tensorHom (C.id (C.tensorObj Y Y)) (frobCap FX))
            (C.rightUnitor (C.tensorObj Y Y)))) =
      C.comp (C.assoc Y (C.tensorObj Y X) X)
        (C.tensorHom (C.id Y)
          (C.comp (C.assoc Y X X)
            (C.comp (C.tensorHom (C.id Y) (frobCap FX)) (C.rightUnitor Y)))) := by
    rw [← C.comp_assoc, pentagon_inv C Y Y X X, C.comp_assoc, C.comp_assoc,
      ← C.comp_assoc (C.assocInv Y Y (C.tensorObj X X)),
      ← C.tensor_id Y Y, ← assocInv_nat C (C.id Y) (C.id Y) (frobCap FX),
      C.comp_assoc, assocInv_rightUnitor_tensor C Y Y]
    simp only [C.tensor_comp, C.id_comp]
  have hinner :
      C.comp (C.leftUnitorInv X)
        (C.comp (C.tensorHom (C.comp (frobCup FX) (C.tensorHom f (C.id X))) (C.id X))
          (C.comp (C.assoc Y X X)
            (C.comp (C.tensorHom (C.id Y) (frobCap FX)) (C.rightUnitor Y)))) = f := by
    have hs : C.tensorHom (C.comp (frobCup FX) (C.tensorHom f (C.id X))) (C.id X) =
        C.comp (C.tensorHom (frobCup FX) (C.id X))
          (C.tensorHom (C.tensorHom f (C.id X)) (C.id X)) := by
      rw [C.tensor_comp, C.id_comp]
    rw [hs]
    have hcomm :
        C.comp (C.tensorHom f (C.id (C.tensorObj X X)))
          (C.tensorHom (C.id Y) (frobCap FX)) =
        C.comp (C.tensorHom (C.id X) (frobCap FX))
          (C.tensorHom f (C.id C.unit)) := by
      rw [C.tensor_comp, C.tensor_comp, C.comp_id, C.id_comp, C.id_comp, C.comp_id]
    calc C.comp (C.leftUnitorInv X)
          (C.comp (C.comp (C.tensorHom (frobCup FX) (C.id X))
            (C.tensorHom (C.tensorHom f (C.id X)) (C.id X)))
            (C.comp (C.assoc Y X X)
              (C.comp (C.tensorHom (C.id Y) (frobCap FX)) (C.rightUnitor Y))))
        = C.comp (C.leftUnitorInv X)
            (C.comp (C.tensorHom (frobCup FX) (C.id X))
              (C.comp (C.comp (C.tensorHom (C.tensorHom f (C.id X)) (C.id X)) (C.assoc Y X X))
                (C.comp (C.tensorHom (C.id Y) (frobCap FX)) (C.rightUnitor Y)))) := by
          simp only [C.comp_assoc]
      _ = C.comp (C.leftUnitorInv X)
            (C.comp (C.tensorHom (frobCup FX) (C.id X))
              (C.comp (C.assoc X X X)
                (C.comp (C.comp (C.tensorHom f (C.id (C.tensorObj X X)))
                  (C.tensorHom (C.id Y) (frobCap FX))) (C.rightUnitor Y)))) := by
          rw [C.assoc_nat, C.tensor_id]
          simp only [C.comp_assoc]
      _ = C.comp (C.comp (C.leftUnitorInv X)
            (C.comp (C.tensorHom (frobCup FX) (C.id X))
              (C.comp (C.assoc X X X)
                (C.comp (C.tensorHom (C.id X) (frobCap FX)) (C.rightUnitor X))))) f := by
          rw [hcomm, C.comp_assoc, C.rightUnitor_nat]
          simp only [C.comp_assoc]
      _ = C.comp (C.id X) f := by rw [snake_right C FX]
      _ = f := C.id_comp f
  calc C.comp (C.tensorHom (C.rightUnitorInv Y) (C.id X))
        (C.comp (C.tensorHom (C.tensorHom (C.id Y)
          (C.comp (frobCup FX) (C.tensorHom f (C.id X)))) (C.id X))
          (C.comp (C.tensorHom (C.assocInv Y Y X) (C.id X))
            (C.comp (C.tensorHom (C.tensorHom (frobCap FY) (C.id X)) (C.id X))
              (C.comp (C.tensorHom (C.leftUnitor X) (C.id X)) (frobCap FX)))))
      = C.comp (C.tensorHom (C.rightUnitorInv Y) (C.id X))
          (C.comp (C.tensorHom (C.tensorHom (C.id Y)
            (C.comp (frobCup FX) (C.tensorHom f (C.id X)))) (C.id X))
            (C.comp (C.comp (C.tensorHom (C.assocInv Y Y X) (C.id X))
              (C.comp (C.assoc (C.tensorObj Y Y) X X)
                (C.comp (C.tensorHom (C.id (C.tensorObj Y Y)) (frobCap FX))
                  (C.rightUnitor (C.tensorObj Y Y))))) (frobCap FY))) := by
        rw [hbot]
        simp only [C.comp_assoc]
    _ = C.comp (C.comp (C.tensorHom (C.rightUnitorInv Y) (C.id X))
          (C.comp (C.comp (C.tensorHom (C.tensorHom (C.id Y)
            (C.comp (frobCup FX) (C.tensorHom f (C.id X)))) (C.id X))
            (C.assoc Y (C.tensorObj Y X) X))
            (C.tensorHom (C.id Y)
              (C.comp (C.assoc Y X X)
                (C.comp (C.tensorHom (C.id Y) (frobCap FX)) (C.rightUnitor Y))))))
          (frobCap FY) := by
        rw [hmid]
        simp only [C.comp_assoc]
    _ = C.comp (C.comp (C.comp (C.tensorHom (C.rightUnitorInv Y) (C.id X))
          (C.assoc Y C.unit X))
          (C.comp (C.tensorHom (C.id Y)
            (C.tensorHom (C.comp (frobCup FX) (C.tensorHom f (C.id X))) (C.id X)))
            (C.tensorHom (C.id Y)
              (C.comp (C.assoc Y X X)
                (C.comp (C.tensorHom (C.id Y) (frobCap FX)) (C.rightUnitor Y))))))
          (frobCap FY) := by
        rw [C.assoc_nat]
        simp only [C.comp_assoc]
    _ = C.comp (C.tensorHom (C.id Y)
          (C.comp (C.leftUnitorInv X)
            (C.comp (C.tensorHom (C.comp (frobCup FX) (C.tensorHom f (C.id X))) (C.id X))
              (C.comp (C.assoc Y X X)
                (C.comp (C.tensorHom (C.id Y) (frobCap FX)) (C.rightUnitor Y))))))
          (frobCap FY) := by
        rw [rightUnitorInv_assoc C Y X]
        simp only [C.tensor_comp, C.id_comp]
    _ = C.comp (C.tensorHom (C.id Y) f) (frobCap FY) := by rw [hinner]

private lemma transpose_id {X : C.Obj} (FX : CommFrobeniusMonoid C X) :
    frobTranspose FX FX (C.id X) = C.id X := by
  apply eq_of_cap_eq C FX
  exact cap_transpose C FX FX (C.id X)

private lemma transpose_comp {X Y Z : C.Obj}
    (FX : CommFrobeniusMonoid C X) (FY : CommFrobeniusMonoid C Y)
    (FZ : CommFrobeniusMonoid C Z) (f : C.Hom X Y) (g : C.Hom Y Z) :
    frobTranspose FX FZ (C.comp f g) =
      C.comp (frobTranspose FY FZ g) (frobTranspose FX FY f) := by
  apply eq_of_cap_eq C FX
  have h1 : C.tensorHom (C.comp (frobTranspose FY FZ g) (frobTranspose FX FY f)) (C.id X) =
      C.comp (C.tensorHom (frobTranspose FY FZ g) (C.id X))
        (C.tensorHom (frobTranspose FX FY f) (C.id X)) := by
    rw [C.tensor_comp, C.id_comp]
  have h2 : C.comp (C.tensorHom (frobTranspose FY FZ g) (C.id X))
        (C.tensorHom (C.id Y) f) =
      C.comp (C.tensorHom (C.id Z) f)
        (C.tensorHom (frobTranspose FY FZ g) (C.id Y)) := by
    rw [C.tensor_comp, C.tensor_comp, C.comp_id, C.id_comp, C.id_comp, C.comp_id]
  calc C.comp (C.tensorHom (frobTranspose FX FZ (C.comp f g)) (C.id X)) (frobCap FX)
      = C.comp (C.tensorHom (C.id Z) (C.comp f g)) (frobCap FZ) :=
        cap_transpose C FX FZ (C.comp f g)
    _ = C.comp (C.tensorHom (C.id Z) f)
          (C.comp (C.tensorHom (C.id Z) g) (frobCap FZ)) := by
        rw [← C.comp_assoc, C.tensor_comp, C.id_comp]
    _ = C.comp (C.tensorHom (C.id Z) f)
          (C.comp (C.tensorHom (frobTranspose FY FZ g) (C.id Y)) (frobCap FY)) := by
        rw [← cap_transpose C FY FZ g]
    _ = C.comp (C.tensorHom (frobTranspose FY FZ g) (C.id X))
          (C.comp (C.tensorHom (C.id Y) f) (frobCap FY)) := by
        rw [← C.comp_assoc, ← h2, C.comp_assoc]
    _ = C.comp (C.tensorHom (frobTranspose FY FZ g) (C.id X))
          (C.comp (C.tensorHom (frobTranspose FX FY f) (C.id X)) (frobCap FX)) := by
        rw [← cap_transpose C FX FY f]
    _ = C.comp (C.tensorHom (C.comp (frobTranspose FY FZ g) (frobTranspose FX FY f)) (C.id X))
          (frobCap FX) := by
        rw [h1, C.comp_assoc]

private lemma transpose_invol {X Y : C.Obj}
    (FX : CommFrobeniusMonoid C X) (FY : CommFrobeniusMonoid C Y) (f : C.Hom X Y) :
    frobTranspose FY FX (frobTranspose FX FY f) = f := by
  apply eq_of_cap_eq C FY
  calc C.comp (C.tensorHom (frobTranspose FY FX (frobTranspose FX FY f)) (C.id Y)) (frobCap FY)
      = C.comp (C.tensorHom (C.id X) (frobTranspose FX FY f)) (frobCap FX) :=
        cap_transpose C FY FX (frobTranspose FX FY f)
    _ = C.comp (C.tensorHom (C.id X) (frobTranspose FX FY f))
          (C.comp (C.swap X X) (frobCap FX)) := by
        rw [frobCap_swap C FX]
    _ = C.comp (C.swap X Y)
          (C.comp (C.tensorHom (frobTranspose FX FY f) (C.id X)) (frobCap FX)) := by
        rw [← C.comp_assoc, C.swap_nat, C.comp_assoc]
    _ = C.comp (C.swap X Y)
          (C.comp (C.tensorHom (C.id Y) f) (frobCap FY)) := by
        rw [cap_transpose C FX FY f]
    _ = C.comp (C.tensorHom f (C.id Y))
          (C.comp (C.swap Y Y) (frobCap FY)) := by
        rw [← C.comp_assoc, ← C.swap_nat, C.comp_assoc]
    _ = C.comp (C.tensorHom f (C.id Y)) (frobCap FY) := by
        rw [frobCap_swap C FY]

private lemma causal_mul_collapse {X : C.Obj} (F : CommFrobeniusMonoid C X)
    (hc : IsCausalMul F) : C.comp F.eps F.eta = C.id X := by
  have hcap : frobCap F = C.comp (C.tensorHom F.eps F.eps) (C.leftUnitor C.unit) := hc
  let g : C.Hom C.unit (C.tensorObj C.unit X) :=
    C.comp F.eta (C.comp F.comul (C.tensorHom F.eps (C.id X)))
  have h1 :
      C.comp (C.assocInv X X X)
        (C.comp (C.tensorHom (frobCap F) (C.id X)) (C.leftUnitor X)) =
      C.comp (C.tensorHom F.eps (C.tensorHom F.eps (C.id X)))
        (C.comp (C.leftUnitor (C.tensorObj C.unit X)) (C.leftUnitor X)) := by
    rw [hcap]
    have hs : C.tensorHom (C.comp (C.tensorHom F.eps F.eps) (C.leftUnitor C.unit)) (C.id X) =
        C.comp (C.tensorHom (C.tensorHom F.eps F.eps) (C.id X))
          (C.tensorHom (C.leftUnitor C.unit) (C.id X)) := by
      rw [C.tensor_comp, C.id_comp]
    rw [hs, ← leftUnitor_tensor C C.unit X]
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (C.assocInv X X X), ← assocInv_nat C F.eps F.eps (C.id X),
      C.comp_assoc, ← C.comp_assoc (C.assocInv C.unit C.unit X), C.inv_assoc, C.id_comp]
  have h2 :
      C.comp (C.tensorHom (C.id X) (frobCup F))
        (C.tensorHom F.eps (C.tensorHom F.eps (C.id X))) =
      C.comp (C.tensorHom F.eps (C.id C.unit)) (C.tensorHom (C.id C.unit) g) := by
    dsimp only [frobCup, g]
    rw [C.tensor_comp, C.tensor_comp, C.id_comp, C.comp_id, C.id_comp, C.comp_assoc]
  have h3 : C.comp g (C.leftUnitor X) = F.eta := by
    dsimp only [g]
    rw [C.comp_assoc, C.comp_assoc, F.comul_left_counit, C.comp_id]
  calc C.comp F.eps F.eta
      = C.comp F.eps (C.comp (C.id C.unit) (C.comp g (C.leftUnitor X))) := by
        rw [h3, C.id_comp]
    _ = C.comp F.eps
          (C.comp (C.comp (C.rightUnitorInv C.unit) (C.leftUnitor C.unit))
            (C.comp g (C.leftUnitor X))) := by
        rw [leftUnitor_unit_eq_rightUnitor_unit C, C.inv_rightUnitor]
    _ = C.comp (C.comp F.eps (C.rightUnitorInv C.unit))
          (C.comp (C.comp (C.leftUnitor C.unit) g) (C.leftUnitor X)) := by
        simp only [C.comp_assoc]
    _ = C.comp (C.rightUnitorInv X)
          (C.comp (C.comp (C.tensorHom F.eps (C.id C.unit)) (C.tensorHom (C.id C.unit) g))
            (C.comp (C.leftUnitor (C.tensorObj C.unit X)) (C.leftUnitor X))) := by
        rw [rightUnitorInv_nat C F.eps, ← C.leftUnitor_nat g]
        simp only [C.comp_assoc]
    _ = C.comp (C.rightUnitorInv X)
          (C.comp (C.tensorHom (C.id X) (frobCup F))
            (C.comp (C.assocInv X X X)
              (C.comp (C.tensorHom (frobCap F) (C.id X)) (C.leftUnitor X)))) := by
        rw [← h2, C.comp_assoc (C.tensorHom (C.id X) (frobCup F)), ← h1]
    _ = C.id X := snake_left C F

end FrobeniusLemmas

section RelModel

private def relFrob (X : Type u) : CommFrobeniusMonoid relCat.{u} X where
  mul p z := p.1 = z ∧ p.2 = z
  eta _ _ := True
  comul x q := x = q.1 ∧ x = q.2
  eps _ _ := True
  mul_comm := by
    funext ⟨x, y⟩ z; apply propext; simp [relCat]
  mul_left_unit := by
    funext x y; apply propext; simp [relCat]
  mul_right_unit := by
    funext x y; apply propext; simp [relCat]
  comul_comm := by
    funext x ⟨y, z⟩; apply propext; simp [relCat, and_comm]
  comul_left_counit := by
    funext x y; apply propext; simp [relCat]
  comul_right_counit := by
    funext x y; apply propext; simp [relCat]
  frobenius_left := by
    funext ⟨x, y⟩ ⟨z, w⟩; apply propext; dsimp only [relCat]
    constructor
    · rintro ⟨⟨a, b, c⟩, ⟨h1, h2, h3⟩, ⟨⟨d, e⟩, f⟩, ⟨h4, h5, h6⟩, ⟨h7, h8⟩, h9⟩
      dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8; subst h9
      exact ⟨_, ⟨rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨a, ⟨h1, h2⟩, h3, h4⟩
      subst h1; subst h2; subst h3; subst h4
      exact ⟨(_, _, _), ⟨rfl, rfl, rfl⟩, ((_, _), _), ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  frobenius_right := by
    funext ⟨x, y⟩ ⟨z, w⟩; apply propext; dsimp only [relCat]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨⟨h1, h2⟩, h3⟩, ⟨d, e, f⟩, ⟨h4, h5, h6⟩, h7, h8, h9⟩
      dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8; subst h9
      exact ⟨_, ⟨rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨a, ⟨h1, h2⟩, h3, h4⟩
      subst h1; subst h2; subst h3; subst h4
      exact ⟨((_, _), _), ⟨⟨rfl, rfl⟩, rfl⟩, (_, _, _), ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

private lemma relFrob_special (X : Type u) :
    relCat.comp (relFrob X).comul (relFrob X).mul = relCat.id X := by
  funext x y; apply propext; simp [relFrob, relCat]

private lemma relFrob_transpose (X Y : Type u) (R : X → Y → Prop) (y : Y) (x : X) :
    frobTranspose (relFrob X) (relFrob Y) R y x ↔ R x y := by
  dsimp only [frobTranspose, frobCup, frobCap, relFrob, relCat]
  constructor
  · rintro ⟨⟨y1, ⟨⟩⟩, h1, ⟨y2, y3, x1⟩,
      ⟨h2, ⟨⟨a, b⟩, ⟨c, _, h3, h4⟩, hR, h5⟩⟩,
      ⟨⟨y4, y5⟩, x2⟩, ⟨h6, h7, h8⟩,
      ⟨⟨⟩, x3⟩, ⟨⟨y6, ⟨h9, h10⟩, _⟩, h11⟩, h12⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hR
    subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
    subst h7; subst h8; subst h9; subst h10; subst h11; subst h12
    exact hR
  · intro hR
    exact ⟨(y, PUnit.unit), rfl, (y, y, x),
      ⟨rfl, ⟨(x, x), ⟨x, trivial, rfl, rfl⟩, hR, rfl⟩⟩,
      ((y, y), x), ⟨rfl, rfl, rfl⟩,
      (PUnit.unit, x), ⟨⟨y, ⟨rfl, rfl⟩, trivial⟩, rfl⟩, rfl⟩

end RelModel

end OMA.P_mo_281926

theorem OMA.solution : type_of% @OMA.S_mo_281926.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C X F
    exact ⟨OMA.P_mo_281926.snake_left C F, OMA.P_mo_281926.snake_right C F⟩
  · intro C X Y Z FX FY FZ f g
    exact ⟨OMA.P_mo_281926.transpose_id C FX,
      OMA.P_mo_281926.transpose_comp C FX FY FZ f g,
      OMA.P_mo_281926.transpose_invol C FX FY f⟩
  · intro C X F hc
    have hcoll := OMA.P_mo_281926.causal_mul_collapse C F hc
    exact ⟨hcoll, fun hu => ⟨hcoll, hu⟩⟩
  · exact ⟨OMA.P_mo_281926.relFrob,
      OMA.P_mo_281926.relFrob_special,
      OMA.P_mo_281926.relFrob_transpose⟩

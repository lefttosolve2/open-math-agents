import OMAStatements.S_mo_162633
import Mathlib

inductive Mo162633D
  | d0
  | g
  | h
  | f1
  | f2

def Mo162633D.leb : Mo162633D → Mo162633D → Bool
  | .d0, .d0 => true
  | .d0, .g => true
  | .d0, .f1 => true
  | .d0, .f2 => true
  | .g, .g => true
  | .g, .f1 => true
  | .g, .f2 => true
  | .h, .h => true
  | .h, .f1 => true
  | .h, .f2 => true
  | .f1, .f1 => true
  | .f2, .f2 => true
  | _, _ => false

instance : Preorder Mo162633D where
  le a b := Mo162633D.leb a b = true
  le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide

lemma Mo162633D.key (x y : Mo162633D) (h1 : leb x .d0 = true) (h2 : leb y .f1 = true)
    (h3 : leb y .f2 = true) (h4 : leb x y = true) : leb y .g = true := by
  revert h1 h2 h3 h4
  cases x <;> cases y <;> decide

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_162633.main := by
  intro H
  let e : {x : Mo162633D // x ≠ .d0} ↪o Mo162633D := OrderEmbedding.subtype _
  let i : {x : Mo162633D // x ≠ .d0} ⥤ Mo162633D := e.monotone.functor
  have hfull : i.Full := inferInstanceAs e.monotone.functor.Full
  have hfaith : i.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have hp := H Mo162633D Mo162633D {x : Mo162633D // x ≠ .d0} (𝟭 _) i inferInstance hfull hfaith
  let G := Comma.snd (𝟭 Mo162633D) i
  have hsub : ∀ X Y : Comma (𝟭 Mo162633D) i, Subsingleton (X ⟶ Y) := fun X Y =>
    ⟨fun a b => Comma.hom_ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  let A1 : Comma (𝟭 Mo162633D) i :=
    ⟨Mo162633D.d0, ⟨.f1, by intro hh; cases hh⟩, homOfLE (rfl : Mo162633D.leb .d0 .f1 = true)⟩
  let A2 : Comma (𝟭 Mo162633D) i :=
    ⟨Mo162633D.d0, ⟨.f2, by intro hh; cases hh⟩, homOfLE (rfl : Mo162633D.leb .d0 .f2 = true)⟩
  let P0 : Comma (𝟭 Mo162633D) i :=
    ⟨Mo162633D.d0, ⟨.g, by intro hh; cases hh⟩, homOfLE (rfl : Mo162633D.leb .d0 .g = true)⟩
  let π1 : P0 ⟶ A1 :=
    ⟨𝟙 _, homOfLE (rfl : Mo162633D.leb .g .f1 = true), Subsingleton.elim _ _⟩
  let π2 : P0 ⟶ A2 :=
    ⟨𝟙 _, homOfLE (rfl : Mo162633D.leb .g .f2 = true), Subsingleton.elim _ _⟩
  have hlim : IsLimit (BinaryFan.mk π1 π2) :=
    BinaryFan.IsLimit.mk _
      (fun {T} u v => ⟨homOfLE (leOfHom u.left),
        homOfLE (Mo162633D.key T.left T.right.val (leOfHom u.left) (leOfHom u.right)
          (leOfHom v.right) (leOfHom T.hom)), Subsingleton.elim _ _⟩)
      (fun _ _ => (hsub _ _).elim _ _) (fun _ _ => (hsub _ _).elim _ _)
      (fun _ _ _ _ _ => (hsub _ _).elim _ _)
  have hl := isLimitOfPreserves G hlim
  have hle : ∀ j, (⟨.h, by intro hh; cases hh⟩ : {x : Mo162633D // x ≠ .d0}) ≤ (pair A1 A2 ⋙ G).obj j := by
    rintro ⟨⟨⟩ | ⟨⟩⟩
    · exact (rfl : Mo162633D.leb .h .f1 = true)
    · exact (rfl : Mo162633D.leb .h .f2 = true)
  let c : Cone (pair A1 A2 ⋙ G) :=
    { pt := ⟨.h, by intro hh; cases hh⟩
      π := { app := fun j => homOfLE (hle j), naturality := fun _ _ _ => Subsingleton.elim _ _ } }
  have := leOfHom (hl.lift c)
  have h2 : Mo162633D.leb .h .g = true := this
  exact absurd h2 (by decide)

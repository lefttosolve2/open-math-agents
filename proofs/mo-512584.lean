import OMAStatements.S_mo_512584
import Mathlib

namespace OMA.D512584

open CategoryTheory

def CC : Type := ℕ ⊕ Unit

instance : Preorder CC := inferInstanceAs (Preorder (ℕ ⊕ Unit))

instance : SmallCategory CC := Preorder.smallCategory CC

def f1 (x : CC) : CC :=
  match (x : ℕ ⊕ Unit) with
  | Sum.inl n => (Sum.inl (n + 1) : ℕ ⊕ Unit)
  | Sum.inr u => (Sum.inr u : ℕ ⊕ Unit)

def fo : Bool → CC → CC
  | false, x => x
  | true, x => f1 x

theorem f1_mono {x y : CC} (h : x ≤ y) : f1 x ≤ f1 y := by
  rcases x with n | u <;> rcases y with m | v
  · exact Sum.inl_le_inl_iff.mpr (by have := Sum.inl_le_inl_iff.mp h; omega)
  · exact absurd h Sum.not_inl_le_inr
  · exact absurd h Sum.not_inr_le_inl
  · exact h

theorem le_f1 (x : CC) : x ≤ f1 x := by
  rcases x with n | u
  · exact Sum.inl_le_inl_iff.mpr (by omega)
  · exact le_rfl

theorem fo_mono {b b' : Bool} {x y : CC} (hb : b ≤ b') (h : x ≤ y) : fo b x ≤ fo b' y := by
  cases b <;> cases b'
  · exact h
  · exact h.trans (le_f1 y)
  · exact absurd hb (by decide)
  · exact f1_mono h

def F : @CategoryTheory.Functor (Bool × CC) (CategoryTheory.prod' Bool CC) CC _ where
  obj p := fo p.1 p.2
  map {p q} g := homOfLE (fo_mono (leOfHom g.1) (leOfHom g.2))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def M : Endofunctor.Algebra (OMA.S_mo_512584.globalEndofunctor F) where
  a := (Functor.const Bool).obj (Sum.inr ())
  str :=
    { app := fun b => homOfLE (by cases b <;> exact le_rfl)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }

theorem key (N : Endofunctor.Algebra (OMA.S_mo_512584.globalEndofunctor F)) (b : Bool) :
    (Sum.inr () : CC) ≤ N.a.obj b := by
  have h1 : f1 (N.a.obj true) ≤ N.a.obj true := leOfHom (N.str.app true)
  have ht : N.a.obj true = Sum.inr () := by
    rcases hN : N.a.obj true with n | u
    · rw [hN] at h1
      have := Sum.inl_le_inl_iff.mp h1
      omega
    · rfl
  have h2 : N.a.obj false ≤ N.a.obj true := leOfHom (N.a.map (homOfLE (by decide : false ≤ true)))
  cases b
  · rw [ht] at h2
    rcases hN : N.a.obj false with n | u
    · rw [hN] at h2; exact absurd h2 Sum.not_inl_le_inr
    · exact le_rfl
  · rw [ht]

def homM (N : Endofunctor.Algebra (OMA.S_mo_512584.globalEndofunctor F)) : M ⟶ N where
  f :=
    { app := fun b => homOfLE (key N b)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  h := by ext; exact Subsingleton.elim _ _

theorem hM : Nonempty (Limits.IsInitial M) :=
  ⟨Limits.IsInitial.ofUniqueHom homM (fun N m => by
    apply Endofunctor.Algebra.Hom.ext
    ext
    exact Subsingleton.elim _ _)⟩

theorem notInit : ¬ Nonempty (Limits.IsInitial (OMA.S_mo_512584.pointwiseAlgebra F M false)) := by
  rintro ⟨hI⟩
  let X : Endofunctor.Algebra (OMA.S_mo_512584.pointwiseEndofunctor F false) :=
    { a := Sum.inl 0, str := homOfLE le_rfl }
  have h : (Sum.inr () : CC) ≤ Sum.inl 0 := leOfHom (hI.to X).f
  exact Sum.not_inr_le_inl h

end OMA.D512584

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512584.main) := by
  intro h
  exact OMA.D512584.notInit ((h Bool OMA.D512584.CC OMA.D512584.F OMA.D512584.M).mp
    OMA.D512584.hM false)

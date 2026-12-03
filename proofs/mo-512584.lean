import OMAStatements.S_mo_512584
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Sum.Order
import Mathlib.Order.Fin.Basic

namespace OMA.X_mo_512584
open CategoryTheory OMA.S_mo_512584

abbrev Cc := ℕ ⊕ Fin 1

def f (a : Fin 2) : Cc → Cc
  | Sum.inl k => Sum.inl (k + a.val)
  | Sum.inr u => Sum.inr u

theorem f_mono {a b : Fin 2} {X Y : Cc} (hab : a ≤ b) (hXY : X ≤ Y) : f a X ≤ f b Y := by
  rcases X with k | u <;> rcases Y with l | v
  · simp only [f, Sum.inl_le_inl_iff] at hXY ⊢
    have : a.val ≤ b.val := hab
    omega
  · exact absurd hXY Sum.not_inl_le_inr
  · exact absurd hXY Sum.not_inr_le_inl
  · simp only [f]; exact hXY

def F : Fin 2 × Cc ⥤ Cc where
  obj p := f p.1 p.2
  map φ := homOfLE (f_mono (leOfHom φ.1) (leOfHom φ.2))
  map_id _ := rfl
  map_comp _ _ := rfl

def M : Endofunctor.Algebra (globalEndofunctor F) where
  a := (Functor.const (Fin 2)).obj (Sum.inr 0)
  str := { app := fun a => homOfLE (le_refl (Sum.inr 0 : Cc)), naturality := fun _ _ _ => rfl }

theorem allinr (N : Endofunctor.Algebra (globalEndofunctor F)) (a : Fin 2) :
    N.a.obj a = Sum.inr 0 := by
  have h1 : N.a.obj 1 = Sum.inr 0 := by
    have h := leOfHom (N.str.app 1)
    change f 1 (N.a.obj 1) ≤ N.a.obj 1 at h
    revert h
    generalize N.a.obj 1 = Y
    rcases Y with k | u
    · intro h
      simp only [f, Sum.inl_le_inl_iff] at h
      omega
    · intro _; exact congrArg Sum.inr (Subsingleton.elim u 0)
  have h0 : N.a.obj 0 = Sum.inr 0 := by
    have h := leOfHom (N.a.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
    rw [h1] at h
    revert h
    generalize N.a.obj 0 = Y
    rcases Y with k | u
    · intro h; exact absurd h Sum.not_inl_le_inr
    · intro _; exact congrArg Sum.inr (Subsingleton.elim u 0)
  match a with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

def toN (N : Endofunctor.Algebra (globalEndofunctor F)) : M ⟶ N where
  f := { app := fun a => homOfLE (le_of_eq (allinr N a).symm), naturality := fun _ _ _ => rfl }
  h := by
    ext a
    exact Subsingleton.elim _ _

def initM : Limits.IsInitial M :=
  Limits.IsInitial.ofUniqueHom (fun N => toN N) (fun N m => by
    apply Endofunctor.Algebra.Hom.ext
    ext a
    exact Subsingleton.elim _ _)

def X : Endofunctor.Algebra (pointwiseEndofunctor F 0) where
  a := Sum.inl 0
  str := homOfLE (le_refl (Sum.inl 0 : Cc))

theorem not_init (hI : Limits.IsInitial (pointwiseAlgebra F M 0)) : False := by
  have h := leOfHom (hI.to X).f
  change (Sum.inr 0 : Cc) ≤ Sum.inl 0 at h
  exact Sum.not_inr_le_inl h

end OMA.X_mo_512584

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512584.main) := by
  intro h
  obtain ⟨hI⟩ := (h (Fin 2) OMA.X_mo_512584.Cc OMA.X_mo_512584.F OMA.X_mo_512584.M).mp
    ⟨OMA.X_mo_512584.initM⟩ 0
  exact OMA.X_mo_512584.not_init hI

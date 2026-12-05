import OMAStatements.S_mo_512584
import Mathlib

open CategoryTheory

namespace OMA.Aux512584

/-- The value category: the chain of naturals together with one extra incomparable point. -/
inductive Cc : Type
  | chain : ℕ → Cc
  | pt : Cc

def Cc.le : Cc → Cc → Prop
  | Cc.chain n, Cc.chain m => n ≤ m
  | Cc.pt, Cc.pt => True
  | _, _ => False

instance : Preorder Cc where
  le := Cc.le
  le_refl a := by
    cases a
    · exact Nat.le_refl _
    · exact trivial
  le_trans a b c h1 h2 := by
    cases a <;> cases b <;> cases c <;>
      first
        | exact Nat.le_trans h1 h2
        | exact trivial
        | exact False.elim h1
        | exact False.elim h2

lemma not_chain_le_pt (n : ℕ) : ¬ Cc.chain n ≤ Cc.pt := fun h => h

lemma not_pt_le_chain (n : ℕ) : ¬ Cc.pt ≤ Cc.chain n := fun h => h

lemma not_succ_chain_le (n : ℕ) : ¬ Cc.chain (n + 1) ≤ Cc.chain n :=
  fun h => Nat.not_succ_le_self n h

/-- The bifunctor on objects: identity at `false`, successor on the chain at `true`. -/
def f : Bool → Cc → Cc
  | false, c => c
  | true, Cc.chain n => Cc.chain (n + 1)
  | true, Cc.pt => Cc.pt

lemma f_mono (a a' : Bool) (c c' : Cc) (h1 : a ≤ a') (h2 : c ≤ c') : f a c ≤ f a' c' := by
  cases a <;> cases a' <;> cases c <;> cases c' <;>
    first
      | exact h2
      | exact False.elim h2
      | exact absurd h1 (by decide)
      | exact Nat.succ_le_succ h2
      | exact Nat.le_succ_of_le h2

def F : Bool × Cc ⥤ Cc where
  obj p := f p.1 p.2
  map {X Y} φ := homOfLE (f_mono _ _ _ _ (leOfHom φ.1) (leOfHom φ.2))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def M : Endofunctor.Algebra (OMA.S_mo_512584.globalEndofunctor F) where
  a := (Functor.const Bool).obj Cc.pt
  str :=
    { app := fun a => homOfLE (by cases a <;> exact le_refl Cc.pt)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }

lemma key (N : Endofunctor.Algebra (OMA.S_mo_512584.globalEndofunctor F)) (a : Bool) :
    N.a.obj a = Cc.pt := by
  have h1 := leOfHom (N.str.app true)
  change f true (N.a.obj true) ≤ N.a.obj true at h1
  have h2 : N.a.obj false ≤ N.a.obj true :=
    leOfHom (N.a.map (homOfLE (Bool.false_le true)))
  rcases ht : N.a.obj true with n | _
  · rw [ht] at h1
    exact absurd h1 (not_succ_chain_le n)
  · cases a
    · rw [ht] at h2
      rcases hf : N.a.obj false with n | _
      · rw [hf] at h2
        exact absurd h2 (not_chain_le_pt n)
      · rfl
    · exact ht

def toHom (N : Endofunctor.Algebra (OMA.S_mo_512584.globalEndofunctor F)) : M ⟶ N where
  f :=
    { app := fun a => homOfLE (le_of_eq (key N a).symm)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  h := by
    ext a
    exact Subsingleton.elim _ _

end OMA.Aux512584

open OMA.Aux512584 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512584.main) := by
  intro h
  have hM : Nonempty (Limits.IsInitial M) := by
    refine ⟨Limits.IsInitial.ofUniqueHom toHom ?_⟩
    intro N m
    apply Endofunctor.Algebra.Hom.ext
    apply NatTrans.ext
    funext a
    exact Subsingleton.elim _ _
  obtain ⟨hI⟩ := (h Bool Cc F M).1 hM false
  let X : Endofunctor.Algebra (OMA.S_mo_512584.pointwiseEndofunctor F false) :=
    ⟨Cc.chain 0, homOfLE (le_refl (Cc.chain 0))⟩
  have h3 := leOfHom (hI.to X).f
  change Cc.pt ≤ Cc.chain 0 at h3
  exact not_pt_le_chain 0 h3

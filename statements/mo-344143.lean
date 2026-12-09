import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Can we reconstruct a regular variety from its D-mod?

Source: https://mathoverflow.net/questions/344143

The Gabriel-Rosenberg reconstruction theorem recovers a quasi-separated scheme from the
pre-additive category of quasi-coherent sheaves on it. This file formalizes the analogous
question for left `D`-modules: whether two regular Noetherian schemes whose pre-additive
categories of (quasi-coherent) left modules over the sheaf of Grothendieck differential
operators are additively equivalent must be isomorphic as schemes.
-/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace OMA.S_mo_344143

universe u

/-- A scheme is regular if all of its stalks are regular local rings. -/
def IsRegularScheme (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

/-- Grothendieck's inductive predicate that an additive endomorphism `P : R →+ R` of a
commutative ring `R` is a differential operator of order at most `n`. -/
def IsDiffOpOfOrder {R : Type u} [CommRing R] : ℕ → (R →+ R) → Prop
  | 0, P => ∀ a b : R, P (a * b) = a * P b
  | n + 1, P =>
      ∀ a : R, ∃ Q : R →+ R, (∀ b : R, Q b = P (a * b) - a * P b) ∧ IsDiffOpOfOrder n Q

/-- A section over an open `U` of the sheaf of Grothendieck differential operators `𝒟_X` on a
scheme `X`: a natural additive endomorphism of `𝒪_X|_U` locally of finite differential order. -/
structure DiffOpSection (X : Scheme.{u}) (U : X.Opens) where
  app : ∀ (V : X.Opens), V ≤ U → (Γ(X, V) →+ Γ(X, V))
  naturality : ∀ (V W : X.Opens) (hW : W ≤ V) (hV : V ≤ U) (s : Γ(X, V)),
    X.presheaf.map (homOfLE hW).op (app V hV s) =
      app W (le_trans hW hV) (X.presheaf.map (homOfLE hW).op s)
  locally_diffOp : ∀ x ∈ U, ∃ (V : X.Opens) (hV : V ≤ U) (n : ℕ),
    x ∈ V ∧ ∀ (W : X.Opens) (hW : W ≤ V), IsDiffOpOfOrder n (app W (le_trans hW hV))

/-- Restriction of a section of `𝒟_X` from `U` to an open subset `U' ≤ U`. -/
def DiffOpSection.restrict {X : Scheme.{u}} {U U' : X.Opens} (P : DiffOpSection X U)
    (h : U' ≤ U) : DiffOpSection X U' where
  app W hW := P.app W (le_trans hW h)
  naturality V W hW hV s := P.naturality V W hW (le_trans hV h) s
  locally_diffOp x hx :=
    Exists.elim (P.locally_diffOp x (h hx)) fun V h1 =>
      Exists.elim h1 fun _ h2 =>
        Exists.elim h2 fun n hn =>
          ⟨V ⊓ U', inf_le_right, n, ⟨hn.1, hx⟩,
            fun W hW => hn.2 W (le_trans hW inf_le_left)⟩

/-- A (quasi-coherent) left `D`-module on a scheme `X`: a quasi-coherent `𝒪_X`-module equipped
with a compatible left action of `𝒟_X` extending the `𝒪_X`-module structure. -/
structure DMod (X : Scheme.{u}) where
  mod : X.Modules
  isQuasicoherent : mod.IsQuasicoherent
  act : ∀ (U : X.Opens), DiffOpSection X U → (Γ(mod, U) →+ Γ(mod, U))
  act_add : ∀ (U : X.Opens) (P Q R : DiffOpSection X U),
    (∀ (V : X.Opens) (hV : V ≤ U), R.app V hV = P.app V hV + Q.app V hV) →
    ∀ m : Γ(mod, U), act U R m = act U P m + act U Q m
  act_mul : ∀ (U : X.Opens) (P Q R : DiffOpSection X U),
    (∀ (V : X.Opens) (hV : V ≤ U), R.app V hV = (P.app V hV).comp (Q.app V hV)) →
    ∀ m : Γ(mod, U), act U R m = act U P (act U Q m)
  act_smul : ∀ (U : X.Opens) (a : Γ(X, U)) (P : DiffOpSection X U),
    (∀ (V : X.Opens) (hV : V ≤ U) (s : Γ(X, V)),
      P.app V hV s = X.presheaf.map (homOfLE hV).op a * s) →
    ∀ m : Γ(mod, U), act U P m = a • m
  act_res : ∀ (U V : X.Opens) (h : V ≤ U) (P : DiffOpSection X U) (m : Γ(mod, U)),
    mod.presheaf.map (homOfLE h).op (act U P m) =
      act V (P.restrict h) (mod.presheaf.map (homOfLE h).op m)

/-- The additive subgroup of `𝒪_X`-module morphisms commuting with the `𝒟_X`-action on every
open subset. -/
noncomputable def dmodHomSubgroup {X : Scheme.{u}} (M N : DMod X) :
    AddSubgroup (M.mod ⟶ N.mod) where
  carrier := { φ : M.mod ⟶ N.mod | ∀ (U : X.Opens) (P : DiffOpSection X U) (m : Γ(M.mod, U)),
    (φ.app U) (M.act U P m) = N.act U P ((φ.app U) m) }
  add_mem' {φ ψ} hf hg U P m :=
    (congrArg₂ (· + ·) (hf U P m) (hg U P m)).trans
      (map_add (N.act U P) ((φ.app U) m) ((ψ.app U) m)).symm
  zero_mem' U P _ := (map_zero (N.act U P)).symm
  neg_mem' {φ} hf U P m :=
    (congrArg Neg.neg (hf U P m)).trans (map_neg (N.act U P) ((φ.app U) m)).symm

noncomputable instance instCategoryDMod (X : Scheme.{u}) : Category (DMod X) where
  Hom M N := dmodHomSubgroup M N
  id M := ⟨𝟙 M.mod, fun _ _ _ => rfl⟩
  comp f g := ⟨f.1 ≫ g.1, fun U P m =>
    (congrArg (g.1.app U) (f.2 U P m)).trans (g.2 U P ((f.1.app U) m))⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

noncomputable instance instPreadditiveDMod (X : Scheme.{u}) : Preadditive (DMod X) where
  homGroup M N := (dmodHomSubgroup M N).toAddCommGroup
  add_comp _ _ _ f f' g := Subtype.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)

/-- Can one recover a regular Noetherian scheme up to isomorphism from the pre-additive
category of (left) `D`-modules on it? -/
theorem main :
    ∀ (X Y : Scheme.{u}) [IsNoetherian X] [IsNoetherian Y],
      IsRegularScheme X → IsRegularScheme Y →
      (∃ E : DMod X ≌ DMod Y, E.functor.Additive) →
      Nonempty (X ≅ Y) := by
  sorry

end OMA.S_mo_344143

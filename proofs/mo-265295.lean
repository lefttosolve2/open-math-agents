import OMAStatements.S_mo_265295
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Tactic.Abel

namespace OMA.P_mo_265295
open OMA.S_mo_265295

universe u

lemma part1 (M : SymMonoidalCat.{u})
    (hc : ∀ y, M.cat.comp (M.braid (M.tensorObj y y) y) (M.assocInv y y y) =
        M.cat.id (M.tensorObj (M.tensorObj y y) y))
    (y : M.cat.Obj) (a b : M.cat.Hom y y) :
    M.cat.comp (M.tensorHom (M.cat.id (M.tensorObj y y)) a)
        (M.tensorHom (M.cat.id (M.tensorObj y y)) b) =
      M.cat.comp (M.tensorHom (M.cat.id (M.tensorObj y y)) b)
        (M.tensorHom (M.cat.id (M.tensorObj y y)) a) := by
  have key : ∀ a : M.cat.Hom y y, M.tensorHom (M.cat.id (M.tensorObj y y)) a =
      M.tensorHom (M.tensorHom (M.cat.id y) a) (M.cat.id y) := by
    intro a
    have h1 := M.assocInv_nat (M.cat.id y) (M.cat.id y) a
    rw [M.tensor_id] at h1
    have h2 := M.braid_nat (M.tensorHom (M.cat.id y) a) (M.cat.id y)
    calc M.tensorHom (M.cat.id (M.tensorObj y y)) a
        = M.cat.comp (M.cat.comp (M.braid (M.tensorObj y y) y) (M.assocInv y y y))
            (M.tensorHom (M.cat.id (M.tensorObj y y)) a) := by rw [hc, M.cat.id_comp]
      _ = M.cat.comp (M.cat.comp (M.braid (M.tensorObj y y) y)
            (M.tensorHom (M.cat.id y) (M.tensorHom (M.cat.id y) a))) (M.assocInv y y y) := by
          rw [M.cat.assoc, h1, ← M.cat.assoc]
      _ = M.cat.comp (M.cat.comp (M.tensorHom (M.tensorHom (M.cat.id y) a) (M.cat.id y))
            (M.braid (M.tensorObj y y) y)) (M.assocInv y y y) := by rw [h2]
      _ = M.tensorHom (M.tensorHom (M.cat.id y) a) (M.cat.id y) := by
          rw [M.cat.assoc, hc, M.cat.comp_id]
  rw [key a, M.tensor_comp, M.tensor_comp, M.cat.comp_id, M.cat.id_comp, M.cat.id_comp,
    M.cat.comp_id]

section Tel
variable {M : Type u} [AddCommMonoid M] (e : M)

open Algebra

def phi : Telescope M e → GrothendieckAddGroup M :=
  Quot.lift (fun p => GrothendieckAddGroup.of p.1 - p.2 • GrothendieckAddGroup.of e) (by
    rintro ⟨x, n⟩ ⟨x', n'⟩ ⟨k, hk⟩
    have h := congrArg (GrothendieckAddGroup.of (M := M)) hk
    simp only [map_add, map_nsmul, add_nsmul] at h
    simp only
    calc GrothendieckAddGroup.of x - n • GrothendieckAddGroup.of e
        = (GrothendieckAddGroup.of x + (n' • GrothendieckAddGroup.of e + k • GrothendieckAddGroup.of e))
          - (n • GrothendieckAddGroup.of e + n' • GrothendieckAddGroup.of e
            + k • GrothendieckAddGroup.of e) := by abel
      _ = (GrothendieckAddGroup.of x' + (n • GrothendieckAddGroup.of e + k • GrothendieckAddGroup.of e))
          - (n • GrothendieckAddGroup.of e + n' • GrothendieckAddGroup.of e
            + k • GrothendieckAddGroup.of e) := by rw [h]
      _ = GrothendieckAddGroup.of x' - n' • GrothendieckAddGroup.of e := by abel)

lemma phi_mk (x : M) (n : ℕ) : phi e (Quot.mk _ (x, n)) =
    GrothendieckAddGroup.of x - n • GrothendieckAddGroup.of e := rfl

lemma of_eq_iff (x y : M) : GrothendieckAddGroup.of x = GrothendieckAddGroup.of y ↔
    ∃ c : (⊤ : AddSubmonoid M), (c : M) + x = c + y :=
  (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).eq_iff_exists

lemma phi_bij (he : IsCofinal e) : Function.Bijective (phi e) := by
  constructor
  · rintro ⟨x, n⟩ ⟨x', n'⟩ h
    rw [phi_mk, phi_mk] at h
    have h2 : GrothendieckAddGroup.of (x + n' • e) = GrothendieckAddGroup.of (x' + n • e) := by
      simp only [map_add, map_nsmul]
      calc GrothendieckAddGroup.of x + n' • GrothendieckAddGroup.of e
          = (GrothendieckAddGroup.of x - n • GrothendieckAddGroup.of e)
            + (n • GrothendieckAddGroup.of e + n' • GrothendieckAddGroup.of e) := by abel
        _ = (GrothendieckAddGroup.of x' - n' • GrothendieckAddGroup.of e)
            + (n • GrothendieckAddGroup.of e + n' • GrothendieckAddGroup.of e) := by rw [h]
        _ = GrothendieckAddGroup.of x' + n • GrothendieckAddGroup.of e := by abel
    obtain ⟨c, hc⟩ := (of_eq_iff _ _).mp h2
    obtain ⟨d, m, hd⟩ := he c
    apply Quot.sound
    refine ⟨m, ?_⟩
    simp only
    calc x + (n' + m) • e = (↑c + (x + n' • e)) + d := by
          rw [add_nsmul, ← hd]; abel
      _ = (↑c + (x' + n • e)) + d := by rw [hc]
      _ = x' + (n + m) • e := by rw [add_nsmul, ← hd]; abel
  · intro g
    obtain ⟨x, y, rfl⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).mk'_surjective g
    obtain ⟨d, m, hd⟩ := he y
    refine ⟨Quot.mk _ (x + d, m), ?_⟩
    rw [phi_mk]
    have hs := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).mk'_spec' x y
    have hd' := congrArg (GrothendieckAddGroup.of (M := M)) hd
    simp only [map_add, map_nsmul] at hd'
    rw [map_add, ← hd']
    change GrothendieckAddGroup.of (y : M) + _ = GrothendieckAddGroup.of x at hs
    calc GrothendieckAddGroup.of x + GrothendieckAddGroup.of d
          - (GrothendieckAddGroup.of (y : M) + GrothendieckAddGroup.of d)
        = GrothendieckAddGroup.of x - GrothendieckAddGroup.of (y : M) := by abel
      _ = _ := by rw [← hs]; abel

end Tel

section Tel2
open Algebra
variable {M : Type u} [AddCommMonoid M]

lemma lift_of {H : Type u} [AddCommGroup H] (f : M →+ H) (x : M) :
    GrothendieckAddGroup.lift f (GrothendieckAddGroup.of x) = f x := by
  have := GrothendieckAddGroup.lift.symm_apply_apply f
  rw [GrothendieckAddGroup.lift_symm_apply] at this
  exact DFunLike.congr_fun this x

lemma lift_unique {H : Type u} [AddCommGroup H] (g₁ g₂ : GrothendieckAddGroup M →+ H)
    (h : g₁.comp GrothendieckAddGroup.of = g₂.comp GrothendieckAddGroup.of) : g₁ = g₂ := by
  apply GrothendieckAddGroup.lift.symm.injective
  rw [GrothendieckAddGroup.lift_symm_apply, GrothendieckAddGroup.lift_symm_apply]
  exact h

lemma part2 (e : M) (he : IsCofinal e) :
    ∃ (inst : AddCommGroup (Telescope M e))
      (ι : @AddMonoidHom M (Telescope M e) _ inst.toAddZeroClass.toAddZero),
      (∀ x, ι x = telescopeOf e x) ∧ @IsGroupCompletion M _ (Telescope M e) inst ι := by
  let E : Telescope M e ≃ GrothendieckAddGroup M := Equiv.ofBijective _ (phi_bij e he)
  letI inst : AddCommGroup (Telescope M e) := E.addCommGroup
  let A : Telescope M e ≃+ GrothendieckAddGroup M := E.addEquiv
  have hA : ∀ t, A t = phi e t := fun t => rfl
  refine ⟨inst, (A.symm : GrothendieckAddGroup M →+ Telescope M e).comp GrothendieckAddGroup.of,
    ?_, ?_⟩
  · intro x
    show A.symm (GrothendieckAddGroup.of x) = _
    rw [AddEquiv.symm_apply_eq, hA, telescopeOf, phi_mk]
    simp
  · intro H _ f
    refine ⟨(GrothendieckAddGroup.lift f).comp (A : Telescope M e →+ _), ?_, ?_⟩
    · ext x
      show GrothendieckAddGroup.lift f (A (A.symm (GrothendieckAddGroup.of x))) = f x
      rw [AddEquiv.apply_symm_apply, lift_of]
    · intro g hg
      have : g.comp (A.symm : _ →+ _) = GrothendieckAddGroup.lift f := by
        apply lift_unique
        ext x
        show g (A.symm (GrothendieckAddGroup.of x)) =
          GrothendieckAddGroup.lift f (GrothendieckAddGroup.of x)
        rw [lift_of, ← hg]
        rfl
      ext t
      have := DFunLike.congr_fun this (A t)
      show g t = GrothendieckAddGroup.lift f (A t)
      rw [← this]
      show g t = g (A.symm (A t))
      rw [AddEquiv.symm_apply_apply]

end Tel2

section Yoneda
open Algebra

lemma part3 (C : SmallCat.{u}) (P : CofinalMonoidPresheaf C) (T K : C.Obj)
    (RT : RepresentsTelescope P T) (RK : RepresentsGroupCompletion P K) : AreIso C T K := by
  letI i1 : ∀ X, AddCommMonoid (P.obj X) := P.addCommMonoid
  letI i2 : ∀ X, AddCommGroup (RK.grp X) := RK.addCommGroup
  let lam : ∀ X, GrothendieckAddGroup (P.obj X) →+ RK.grp X :=
    fun X => GrothendieckAddGroup.lift (RK.ι X)
  have lam_bij : ∀ X, Function.Bijective (lam X) := by
    intro X
    obtain ⟨μ, hμ, -⟩ := RK.isGC X (GrothendieckAddGroup (P.obj X)) GrothendieckAddGroup.of
    have h1 : μ.comp (lam X) = AddMonoidHom.id _ := by
      apply lift_unique
      ext x
      show μ (lam X (GrothendieckAddGroup.of x)) = GrothendieckAddGroup.of x
      rw [show lam X (GrothendieckAddGroup.of x) = RK.ι X x from lift_of _ _]
      exact DFunLike.congr_fun hμ x
    have h2 : (lam X).comp μ = AddMonoidHom.id _ := by
      obtain ⟨g, -, hg⟩ := RK.isGC X (RK.grp X) (RK.ι X)
      have e1 := hg ((lam X).comp μ) (by
        show ((lam X).comp μ).comp (RK.ι X) = RK.ι X
        ext x
        show lam X (μ (RK.ι X x)) = RK.ι X x
        rw [show μ (RK.ι X x) = GrothendieckAddGroup.of x from DFunLike.congr_fun hμ x]
        exact lift_of _ _)
      have e2 := hg (AddMonoidHom.id _) (by
        show (AddMonoidHom.id _).comp (RK.ι X) = RK.ι X
        ext x; rfl)
      rw [e1, e2]
    refine Function.bijective_iff_has_inverse.mpr ⟨μ, fun x => ?_, fun x => ?_⟩
    · exact DFunLike.congr_fun h1 x
    · exact DFunLike.congr_fun h2 x
  let theta : ∀ X, Telescope (P.obj X) (P.cofinalElem X) → RK.grp X :=
    fun X t => lam X (phi (P.cofinalElem X) t)
  have theta_bij : ∀ X, Function.Bijective (theta X) :=
    fun X => (lam_bij X).comp (phi_bij _ (P.cofinal_spec X))
  have theta_mk : ∀ X (x : P.obj X) (n : ℕ),
      theta X (Quot.mk _ (x, n)) = RK.ι X x - n • RK.ι X (P.cofinalElem X) := by
    intro X x n
    show GrothendieckAddGroup.lift (RK.ι X) (GrothendieckAddGroup.of x -
      n • GrothendieckAddGroup.of (P.cofinalElem X)) = _
    rw [map_sub, map_nsmul, lift_of, lift_of]
  have theta_nat : ∀ {X Y} (f : C.Hom X Y) (t : Telescope (P.obj Y) (P.cofinalElem Y)),
      RK.grpMap f (theta Y t) = theta X (telescopeMap P f t) := by
    intro X Y f t
    induction t using Quot.ind with
    | mk p =>
      obtain ⟨y, n⟩ := p
      show _ = theta X (Quot.mk _ (P.map f y, n))
      rw [theta_mk, theta_mk, map_sub, map_nsmul, RK.grpMap_ι, RK.grpMap_ι, P.map_cofinal]
  have from_nat : ∀ {X Y} (f : C.Hom X Y) (s : RK.grp Y),
      RK.fromGrp X (RK.grpMap f s) = C.comp f (RK.fromGrp Y s) := by
    intro X Y f s
    have := RK.nat f (RK.fromGrp Y s)
    rw [RK.right_inv] at this
    rw [← this, RK.left_inv]
  let Φ : ∀ X, C.Hom X T → C.Hom X K := fun X g => RK.fromGrp X (theta X (RT.toTel X g))
  have Φ_nat : ∀ {X Y} (f : C.Hom X Y) (g : C.Hom Y T), Φ X (C.comp f g) = C.comp f (Φ Y g) := by
    intro X Y f g
    simp only [Φ]
    rw [RT.nat, ← theta_nat, from_nat]
  have Φ_bij : ∀ X, Function.Bijective (Φ X) := by
    intro X
    have b1 : Function.Bijective (RT.toTel X) :=
      Function.bijective_iff_has_inverse.mpr ⟨RT.fromTel X, RT.left_inv X, RT.right_inv X⟩
    have b2 : Function.Bijective (RK.fromGrp X) :=
      Function.bijective_iff_has_inverse.mpr ⟨RK.toGrp X, RK.right_inv X, RK.left_inv X⟩
    exact b2.comp ((theta_bij X).comp b1)
  let EK := Equiv.ofBijective _ (Φ_bij K)
  refine ⟨Φ T (C.id T), EK.symm (C.id K), ?_, ?_⟩
  · apply (Φ_bij T).1
    rw [Φ_nat]
    have : Φ K (EK.symm (C.id K)) = C.id K := EK.apply_symm_apply _
    rw [this, C.comp_id]
  · have h1 := Φ_nat (EK.symm (C.id K)) (C.id T)
    rw [C.comp_id] at h1
    have : Φ K (EK.symm (C.id K)) = C.id K := EK.apply_symm_apply _
    rw [← h1, this]

end Yoneda

def H4 : Bool → Bool → Type
  | true, true => Bool
  | _, _ => Unit

def cmp4 : ∀ {X Y Z : Bool}, H4 X Y → H4 Y Z → H4 X Z
  | true, true, true, f, g => (f && g : Bool)
  | true, false, true, _, _ => (false : Bool)
  | false, _, _, _, _ => ()
  | true, _, false, _, _ => ()

def id4 : ∀ X : Bool, H4 X X
  | true => (true : Bool)
  | false => ()

def C4 : SmallCat.{0} where
  Obj := Bool
  Hom := H4
  id := id4
  comp := cmp4
  id_comp := by
    intro X Y f
    cases X <;> cases Y <;> (try cases f) <;> rfl
  comp_id := by
    intro X Y f
    cases X <;> cases Y <;> (try cases f) <;> rfl
  assoc := by
    intro W X Y Z f g h
    cases W <;> cases X <;> cases Y <;> cases Z <;> (try cases f) <;> (try cases g) <;>
      (try cases h) <;> rfl

lemma part4 : ∃ (C : SmallCat.{0}) (T K : C.Obj),
      (∀ X, Nonempty (C.Hom X T) ∧ ∀ f g : C.Hom X T, f = g) ∧
      (∃ (X : C.Obj) (k₁ k₂ : C.Hom X K), k₁ ≠ k₂) ∧
      ¬ AreIso C T K := by
  refine ⟨C4, false, true, ?_, ⟨true, (true : Bool), (false : Bool), fun h => Bool.noConfusion (h : (true : Bool) = false)⟩, ?_⟩
  · intro X
    cases X
    · exact ⟨⟨()⟩, fun f g => rfl⟩
    · exact ⟨⟨()⟩, fun f g => rfl⟩
  · rintro ⟨f, g, -, h2⟩
    exact Bool.false_ne_true h2

end OMA.P_mo_265295

open OMA.P_mo_265295 in
/-- Eckmann–Hilton-style swap for part 1; telescope ≅ Grothendieck group (via cofinality) for
part 2; Yoneda with the natural bijection Tel ≅ P^gr for part 3; a two-object category for part 4. -/
theorem OMA.solution : type_of% @OMA.S_mo_265295.main := by
  refine ⟨fun M hc y a b => ⟨M.tensorObj y y, part1 M hc y a b⟩, fun M _ e he => part2 e he,
    fun C P T K RT RK => part3 C P T K RT RK, part4⟩

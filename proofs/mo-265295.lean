import OMAStatements.S_mo_265295
import Mathlib

-- Problem: mo-265295
-- Upstream: https://mathoverflow.net/questions/265295
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_265295
open OMA.S_mo_265295
universe u
variable {M : Type u} [AddCommMonoid M] (e : M)

def t (x : M) (n : ℕ) : Telescope M e := Quot.mk (TelRel e) (x,n)

theorem shift (a b c : M × ℕ) (h : TelRel e b c) :
    t e (a.1 + b.1) (a.2 + b.2) = t e (a.1 + c.1) (a.2 + c.2) := by
  obtain ⟨k,hk⟩ := h
  apply Quot.sound
  refine ⟨k, ?_⟩
  simp only [add_assoc, add_smul] at hk ⊢
  rw [add_left_comm b.1 (a.2 • e), add_left_comm c.1 (a.2 • e), hk]

instance : Zero (Telescope M e) := ⟨t e 0 0⟩
instance : Add (Telescope M e) where
  add := Quot.lift₂ (fun a b => t e (a.1 + b.1) (a.2 + b.2)) (shift e)
    (by
      intro a b c h
      rw [add_comm a.1, add_comm a.2, add_comm b.1, add_comm b.2]
      exact shift e c a b h)
instance : AddCommMonoid (Telescope M e) where
  zero_add := by
    rintro ⟨x,n⟩
    change t e (0+x) (0+n) = t e x n
    simp
  add_zero := by
    rintro ⟨x,n⟩
    change t e (x+0) (n+0) = t e x n
    simp
  add_comm := by
    rintro ⟨x,n⟩ ⟨y,m⟩
    change t e (x+y) (n+m) = t e (y+x) (m+n)
    rw [add_comm, add_comm n]
  add_assoc := by
    rintro ⟨x,n⟩ ⟨y,m⟩ ⟨z,l⟩
    change t e (x+y+z) (n+m+l) = t e (x+(y+z)) (n+(m+l))
    rw [add_assoc, add_assoc]
  nsmul := fun n x => nsmulRec n x

theorem invExists (he : IsCofinal e) (a : Telescope M e) : ∃ b, b + a = 0 := by
  induction a using Quot.ind with
  | _ p =>
    obtain ⟨y,n,h⟩ := he p.1
    refine ⟨t e (y + p.2 • e) n, ?_⟩
    change t e (y + p.2 • e + p.1) (n+p.2) = t e 0 0
    apply Quot.sound
    refine ⟨0, ?_⟩
    simp only [add_zero, zero_add, zero_smul, add_smul, ← h]
    ac_rfl

noncomputable abbrev groupOf (he : IsCofinal e) : AddCommGroup (Telescope M e) where
  __ := (inferInstance : AddCommMonoid (Telescope M e))
  neg a := (invExists e he a).choose
  neg_add_cancel a := (invExists e he a).choose_spec
  zsmul
    | .ofNat n, x => n • x
    | .negSucc n, x => (invExists e he ((n+1) • x)).choose

def inc : M →+ Telescope M e where
  toFun := telescopeOf e
  map_zero' := rfl
  map_add' _ _ := rfl

variable {G : Type u} [AddCommGroup G]
def extend (f : M →+ G) : Telescope M e →+ G :=
  AddMonoidHom.mk' (Quot.lift (fun p : M × ℕ => f p.1 - p.2 • f e) (by
    rintro p q ⟨k,h⟩
    have hh := congrArg f h
    simp only [map_add, map_nsmul, add_smul, ← add_assoc, add_left_inj] at hh
    exact sub_eq_sub_iff_add_eq_add.mpr hh)) (by
      rintro ⟨x,n⟩ ⟨y,m⟩
      change f (x+y) - (n+m) • f e = f x - n • f e + (f y - m • f e)
      rw [map_add, add_smul]
      abel)

theorem extendsInc (f : M →+ G) : (extend e f).comp (inc e) = f := by
  ext x
  change f x - (0 : ℕ) • f e = f x
  simp

theorem uniqueExt (f : M →+ G) (g : Telescope M e →+ G) (h : g.comp (inc e) = f) :
    g = extend e f := by
  have hg (x : M) : g (inc e x) = f x := DFunLike.congr_fun h x
  ext ⟨x,n⟩
  change g (t e x n) = f x - n • f e
  rw [eq_sub_iff_add_eq, ← hg, ← hg, ← map_nsmul, ← map_add, ← map_nsmul]
  apply congrArg g
  change t e (x + n • e) (n+0) = t e x 0
  apply Quot.sound
  exact ⟨0, by simp⟩

theorem bij (he : IsCofinal e) (f : M →+ G) (hf : IsGroupCompletion M G f) :
    Function.Bijective (extend e f) := by
  let _ := groupOf e he
  obtain ⟨g,hg,_⟩ := hf (Telescope M e) (inc e)
  have l : g.comp (extend e f) = AddMonoidHom.id _ := by
    apply Eq.trans _ (uniqueExt e (inc e) (AddMonoidHom.id _) rfl).symm
    apply uniqueExt
    rw [AddMonoidHom.comp_assoc, extendsInc, hg]
  have r : (extend e f).comp g = AddMonoidHom.id _ := by
    apply (hf G f).unique _ (show (AddMonoidHom.id G).comp f = f from rfl)
    rw [AddMonoidHom.comp_assoc, hg, extendsInc]
  exact Function.bijective_iff_has_inverse.mpr ⟨g,
    fun x => DFunLike.congr_fun l x, fun x => DFunLike.congr_fun r x⟩

theorem represent {C : SmallCat.{u}} (P : CofinalMonoidPresheaf C) (T K : C.Obj)
    (A : RepresentsTelescope P T) (B : RepresentsGroupCompletion P K) : AreIso C T K := by
  let _ := P.addCommMonoid
  let _ := B.addCommGroup
  let F (X : C.Obj) (h : C.Hom X T) :=
    B.fromGrp X (extend (P.cofinalElem X) (B.ι X) (A.toTel X h))
  have bf (X : C.Obj) : Function.Bijective (F X) := by
    exact (Function.bijective_iff_has_inverse.mpr
      ⟨B.toGrp X, B.right_inv X, B.left_inv X⟩).comp
      ((bij _ (P.cofinal_spec X) _ (B.isGC X)).comp
        (Function.bijective_iff_has_inverse.mpr ⟨A.fromTel X, A.left_inv X, A.right_inv X⟩))
  have nat {X Y : C.Obj} (f : C.Hom X Y) (g : C.Hom Y T) :
      F X (C.comp f g) = C.comp f (F Y g) := by
    apply Function.LeftInverse.injective (show Function.LeftInverse (B.fromGrp X)
      (B.toGrp X) from B.left_inv X)
    dsimp only [F]
    rw [B.right_inv, B.nat, B.right_inv, A.nat]
    generalize A.toTel Y g = z
    induction z using Quot.ind with
    | _ p =>
      change B.ι X (P.map f p.1) - p.2 • B.ι X (P.cofinalElem X) =
        B.grpMap f (B.ι Y p.1 - p.2 • B.ι Y (P.cofinalElem Y))
      rw [map_sub, map_nsmul, B.grpMap_ι, B.grpMap_ι, P.map_cofinal]
  obtain ⟨g,hg⟩ := (bf K).2 (C.id K)
  have h : C.comp g (F T (C.id T)) = C.id K := by
    rw [← nat, C.comp_id, hg]
  refine ⟨F T (C.id T), g, (bf T).1 ?_, h⟩
  rw [nat, hg, C.comp_id]

def carrier : Bool → Type := fun b => if b then Bool else Unit

def exampleCat : SmallCat.{0} where
  Obj := Bool
  Hom X Y := carrier X → carrier Y
  id _ := id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end OMA.Aux_mo_265295

open OMA.Aux_mo_265295

theorem OMA.solution : type_of% @OMA.S_mo_265295.main := by
  refine ⟨?_, ?_, fun _ => represent, ?_⟩
  · intro M h y a b
    let i := M.cat.id y
    refine ⟨M.tensorObj y y, ?_⟩
    have move : M.tensorHom (M.cat.id (M.tensorObj y y)) a =
        M.tensorHom (M.tensorHom i a) i := by
      calc
        _ = M.cat.comp (M.cat.comp (M.braid (M.tensorObj y y) y) (M.assocInv y y y))
            (M.tensorHom (M.tensorHom i i) a) := by
              unfold i
              rw [h, M.cat.id_comp, M.tensor_id]
        _ = _ := by
          rw [M.cat.assoc, M.assocInv_nat, ← M.cat.assoc, M.braid_nat,
            M.cat.assoc, h, M.cat.comp_id]
    rw [move, M.tensor_comp, M.tensor_comp]
    unfold i
    rw [M.cat.comp_id, M.cat.id_comp, M.cat.id_comp, M.cat.comp_id]
  · intro M inst e he
    refine ⟨groupOf e he, inc e, fun _ => rfl, ?_⟩
    intro H hH f
    exact ⟨extend e f, extendsInc e f, fun g => uniqueExt e f g⟩
  · have ht : ∀ X, Nonempty (exampleCat.Hom X false) ∧
        ∀ f g : exampleCat.Hom X false, f = g := by
      intro X
      change Nonempty (carrier X → Unit) ∧ ∀ f g : carrier X → Unit, f = g
      exact ⟨⟨fun _ => ()⟩, fun _ _ => Subsingleton.elim _ _⟩
    let a : exampleCat.Hom false true := fun _ => false
    let b : exampleCat.Hom false true := fun _ => true
    have ne : a ≠ b := fun h => Bool.false_ne_true (congrFun h ())
    refine ⟨exampleCat, false, true, ht, ⟨false,a,b,ne⟩, ?_⟩
    rintro ⟨f,g,_,h⟩
    apply ne
    have eq := congrArg (fun z => exampleCat.comp z f)
      ((ht false).2 (exampleCat.comp a g) (exampleCat.comp b g))
    exact funext fun x => (congrFun h (a x)).symm.trans
      ((congrFun eq x).trans (congrFun h (b x)))

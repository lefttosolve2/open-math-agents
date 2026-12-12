import OMAStatements.S_mo_404824
import Mathlib

open OMA.S_mo_404824

namespace OMA.P_mo_404824

variable {R : CRing} {r : Nat} {hr : 0 < r}

instance moduleGroup (M : RMod R) : AddCommGroup M.carrier where
  zero := M.zero
  add := M.add
  neg := M.neg
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_zero x := (M.add_comm x M.zero).trans (M.zero_add x)
  neg_add_cancel := M.add_left_neg
  nsmul := @nsmulRec M.carrier ⟨M.zero⟩ ⟨M.add⟩
  zsmul := @zsmulRec M.carrier ⟨M.zero⟩ ⟨M.add⟩ ⟨M.neg⟩ (@nsmulRec M.carrier ⟨M.zero⟩ ⟨M.add⟩)

lemma zeroScalar (M : RMod R) (x : M.carrier) : M.smul R.zero x = M.zero := by
  have h := M.add_smul R.zero R.zero x
  rw [R.zero_add] at h
  exact add_left_cancel (b := M.smul R.zero x) (c := M.zero)
    (h.symm.trans (add_zero _).symm)

def scalar (M : RMod R) (a : R.carrier) : M.carrier →+ M.carrier :=
  AddMonoidHom.mk' (M.smul a) (M.smul_add a)

def action (E : CyclicGMod R r hr) (a : Fin r) : E.mod.carrier →+ E.mod.carrier :=
  AddMonoidHom.mk' (E.act a) (E.act_add a)

lemma castScalar (M : RMod R) (n : Nat) (x : M.carrier) :
    M.smul (natCast R n) x = n • x := by
  induction n with
  | zero => exact zeroScalar M x
  | succ n ih =>
    change M.smul (R.add (natCast R n) R.one) x = _
    rw [M.add_smul, M.one_smul, ih, succ_nsmul]
    rfl

lemma invariantExact (u : R.carrier) (hu : R.mul u (natCast R r) = R.one)
    {A B C : CyclicGMod R r hr} (f : GModHom A B) (g : GModHom B C)
    (h : IsGShortExact f g) : IsShortExact (invMap f) (invMap g) := by
  haveI : NeZero r := ⟨Nat.ne_of_gt hr⟩
  rcases h with ⟨hinj, hsurj, hker⟩
  refine ⟨fun x y e => Subtype.ext (hinj _ _ (congrArg Subtype.val e)), ?_, ?_⟩
  · intro z
    rcases hsurj z.val with ⟨x, hx⟩
    let s := Finset.univ.sum (fun a : Fin r => B.act a x)
    have hs (a : Fin r) : B.act a s = s := by
      change action B a s = s
      rw [show s = Finset.univ.sum (fun b : Fin r => B.act b x) from rfl, map_sum]
      simp only [action, AddMonoidHom.mk'_apply, ← B.add_act]
      exact Equiv.sum_comp (Equiv.addLeft a) (fun b => B.act b x)
    refine ⟨⟨B.mod.smul u s, fun a => by rw [B.act_smul, hs]⟩, Subtype.ext ?_⟩
    change g.toHom.fn (B.mod.smul u s) = z.val
    let G : B.mod.carrier →+ C.mod.carrier := AddMonoidHom.mk' g.toHom.fn g.toHom.map_add
    rw [g.toHom.map_smul]
    change C.mod.smul u (G (Finset.univ.sum (fun a : Fin r => B.act a x))) = z.val
    rw [map_sum]
    have he (a : Fin r) : G (B.act a x) = z.val := by
      change g.toHom.fn (B.act a x) = z.val
      rw [g.equiv, hx, z.property]
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← castScalar, ← C.mod.mul_smul, hu, C.mod.one_smul]
  · intro y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := (hker y.val).mp (congrArg Subtype.val hy)
      exact ⟨⟨x, fun a => hinj _ _ (by rw [f.equiv, hx, y.property])⟩, Subtype.ext hx⟩
    · rintro ⟨x, hx⟩
      exact Subtype.ext ((hker y.val).mpr ⟨x.val, congrArg Subtype.val hx⟩)

def stream (M : RMod R) : RMod R where
  carrier := Nat → M.carrier
  zero _ := M.zero
  add x y n := M.add (x n) (y n)
  neg x n := M.neg (x n)
  smul a x n := M.smul a (x n)
  add_assoc x y z := funext fun n => M.add_assoc (x n) (y n) (z n)
  add_comm x y := funext fun n => M.add_comm (x n) (y n)
  zero_add x := funext fun n => M.zero_add (x n)
  add_left_neg x := funext fun n => M.add_left_neg (x n)
  one_smul x := funext fun n => M.one_smul (x n)
  mul_smul a b x := funext fun n => M.mul_smul a b (x n)
  smul_add a x y := funext fun n => M.smul_add a (x n) (y n)
  add_smul a b x := funext fun n => M.add_smul a b (x n)

def first (M : RMod R) : RModHom M (stream M) where
  fn x := fun | 0 => x | _ + 1 => M.zero
  map_add x y := funext fun | 0 => rfl | _ + 1 => (M.zero_add M.zero).symm
  map_smul a x := funext fun | 0 => rfl | _ + 1 => (scalar M a).map_zero.symm

def tail (M : RMod R) : RModHom (stream M) (stream M) :=
  ⟨fun s n => s (n + 1), fun _ _ => rfl, fun _ _ => rfl⟩

lemma streamExact (M : RMod R) : IsShortExact (first M) (tail M) := by
  refine ⟨fun x y h => congrFun h 0, fun s => ⟨(fun | 0 => M.zero | n + 1 => s n), rfl⟩, ?_⟩
  intro s
  constructor
  · intro h
    exact ⟨s 0, funext fun | 0 => rfl | n + 1 => (congrFun h n).symm⟩
  · rintro ⟨x, rfl⟩
    rfl

def streamG (E : CyclicGMod R r hr) : CyclicGMod R r hr :=
  ⟨stream E.mod, fun a s n => E.act a (s n),
   fun s => funext fun n => E.zero_act (s n),
   fun a b s => funext fun n => E.add_act a b (s n),
   fun a x y => funext fun n => E.act_add a (x n) (y n),
   fun a c s => funext fun n => E.act_smul a c (s n)⟩

lemma classZero (M : RMod R) : k0ModClass M = k0ModZero R := by
  apply Quot.sound
  let S := stream M
  refine K0ModRel.trans (y := ([M, S], [S])) ?_ ?_
  · exact .add_congr (.refl ([M], [])) (.symm (.cancel S))
  · refine K0ModRel.trans (y := ([S], [S])) ?_ (.cancel S)
    exact .add_congr (.symm (.exact (first M) (tail M) (streamExact M))) (.refl ([], [S]))

lemma classGZero (E : CyclicGMod R r hr) : k0GClass E = Quot.mk (K0GModRel R r hr) ([], []) := by
  let S := streamG E
  let f : GModHom E S :=
    ⟨first E.mod, fun a x => funext fun | 0 => rfl | _ + 1 => (action E a).map_zero.symm⟩
  let g : GModHom S S := ⟨tail E.mod, fun _ _ => rfl⟩
  apply Quot.sound
  refine K0GModRel.trans (y := ([E, S], [S])) ?_ ?_
  · exact .add_congr (.refl ([E], [])) (.symm (.cancel S))
  · refine K0GModRel.trans (y := ([S], [S])) ?_ (.cancel S)
    exact .add_congr (.symm (.exact f g (streamExact E.mod))) (.refl ([], [S]))

end OMA.P_mo_404824

open OMA.P_mo_404824

theorem OMA.solution : type_of% @OMA.S_mo_404824.main := by
  constructor
  · intro R r hr u hu
    refine ⟨fun f g h => invariantExact u hu f g h, fun _ => k0ModZero R, ?_⟩
    simp only [classZero, eq_self, implies_true, and_self]
    exact ⟨fun _ _ => rfl, trivial⟩
  · refine ⟨by decide, by rfl, ?_⟩
    simp only [classGZero]
    rfl

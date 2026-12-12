import OMAStatements.S_mo_44237
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Prod

open OMA.S_mo_44237

namespace OMA.P_mo_44237

lemma scalar_eq {K : FieldData} (V : VecSpace K) {v : V.carrier}
    (hv : v ≠ V.zero) {a b : K.carrier} (h : V.smul a v = V.smul b v) :
    a = b := by
  by_contra hne
  have hd : K.add a (K.neg b) ≠ K.zero := by
    intro hz
    have he := congrArg (fun t => K.add t b) hz
    rw [K.add_assoc, K.add_left_neg, K.add_comm a K.zero, K.zero_add, K.zero_add] at he
    exact hne he
  have hz (c : K.carrier) : V.smul c V.zero = V.zero := by
    have he := V.smul_add c V.zero V.zero
    rw [V.zero_add] at he
    have hc := congrArg (V.add (V.neg (V.smul c V.zero))) he.symm
    rw [← V.add_assoc, V.add_left_neg, V.zero_add] at hc
    exact hc
  have he : V.smul (K.add a (K.neg b)) v = V.smul K.zero v := by
    rw [V.add_smul, h, ← V.add_smul, K.add_comm b, K.add_left_neg]
  have h0 : V.smul K.zero v = V.zero := by
    have he := V.add_smul K.zero K.zero v
    rw [K.zero_add] at he
    have hc := congrArg (V.add (V.neg (V.smul K.zero v))) he.symm
    rw [← V.add_assoc, V.add_left_neg, V.zero_add] at hc
    exact hc
  rw [h0] at he
  have hc := congrArg (V.smul (K.inv (K.add a (K.neg b)))) he
  rw [← V.mul_smul, K.mul_comm, K.mul_inv_cancel _ hd, V.one_smul, hz] at hc
  exact hv hc

lemma det_obstruction (B : BundleDetModel) (E F : B.Bundle) (D : B.Pic.carrier)
    (h : B.det F = B.Pic.add (B.det E) D) (hn : D ≠ B.Pic.zero) : ¬ B.Iso E F := by
  intro hi
  rw [← B.det_of_iso E F hi] at h
  have hc := congrArg (B.Pic.add (B.Pic.neg (B.det E))) h
  rw [← B.Pic.add_assoc, B.Pic.add_left_neg, B.Pic.zero_add] at hc
  exact hn hc.symm

abbrev field3 : FieldData where
  carrier := ZMod 3
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  zero_ne_one := zero_ne_one
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  mul_inv_cancel := fun _ => mul_inv_cancel₀

abbrev space3 : VecSpace field3 where
  carrier := ZMod 3 × ZMod 3
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· • ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul _

def fst3 : LinMap space3 space3 where
  fn x := (x.1, 0)
  map_zero := rfl
  map_add _ _ := Prod.ext rfl (zero_add _).symm
  map_smul a _ := Prod.ext rfl (mul_zero (a : ZMod 3)).symm

def complete3 : CompleteMap2 space3 space3 where
  f1 := fst3
  f2 x := Quot.mk _ (0, x.1.2)
  f2_inv := Quot.lift (fun y => ⟨(0, y.2), rfl⟩) (by
    intro y z ⟨x, hx⟩
    have he : y.2 + -z.2 = (0 : ZMod 3) := congrArg Prod.snd hx
    exact Subtype.ext (Prod.ext rfl (sub_eq_zero.mp (by rwa [sub_eq_add_neg]))))
  f2_left_inv x := by
    have he : x.1.1 = (0 : ZMod 3) := congrArg Prod.fst x.2
    exact Subtype.ext (Prod.ext he.symm rfl)
  f2_right_inv := by
    intro q
    induction q using Quot.inductionOn with
    | _ y =>
      apply Quot.sound
      exact ⟨(-y.1, 0), Prod.ext (zero_add _) (add_neg_cancel _)⟩
  f2_zero := rfl
  f2_smul a x := by
    apply congrArg (Quot.mk (CokerRel fst3))
    exact Prod.ext (mul_zero (a : ZMod 3)).symm rfl

abbrev bundles : BundleDetModel where
  Pic := ⟨ℤ, 0, (· + ·), Neg.neg, add_assoc, add_comm, zero_add, neg_add_cancel⟩
  Bundle := ℤ
  Iso E F := E = F
  det := id
  det_of_iso _ _ h := h

end OMA.P_mo_44237

open OMA.P_mo_44237

theorem OMA.solution : type_of% @OMA.S_mo_44237.main := by
  classical
  refine ⟨?_, ?_, det_obstruction, ?_⟩
  · intro K E F M
    let f : Coimage M.f1 → ImSub M.f1 :=
      Quot.lift (fun x => ⟨M.f1.fn x, x, rfl⟩)
        (fun _ _ h => Subtype.ext h)
    let g (y : ImSub M.f1) : Coimage M.f1 := Quot.mk _ (Classical.choose y.2)
    refine ⟨fun p => (f p.1, M.f2 p.2), fun q => (g q.1, M.f2_inv q.2), ?_, ?_, ?_, ?_⟩
    · rintro ⟨c, k⟩
      refine Prod.ext ?_ (M.f2_left_inv k)
      induction c using Quot.inductionOn with
      | _ x => exact Quot.sound (Classical.choose_spec (f (Quot.mk _ x)).2)
    · rintro ⟨y, q⟩
      exact Prod.ext (Subtype.ext (Classical.choose_spec y.2)) (M.f2_right_inv q)
    · intros
      rfl
    · intros
      rfl
  · intro K E F M lam _ hl ⟨x, hx⟩ ⟨k, hk⟩ fwd hfst hsnd ⟨mu, hm⟩
    let c : Coimage M.f1 := Quot.mk _ x
    have hi : M.f1.fn x = F.smul mu (M.f1.fn x) := by
      have he := congrArg (fun q : ImSub M.f1 × CokerQuot M.f1 => q.1.1) (hm (c, k))
      change (fwd (Quot.mk _ x, k)).1.1 =
        F.smul mu (fwd (Quot.mk _ x, k)).1.1 at he
      rwa [hfst] at he
    have hmu := scalar_eq F hx ((F.one_smul _).trans hi)
    have he := congrArg Prod.snd (hm (c, k))
    change smulCoker M.f1 lam (fwd (c, k)).2 = smulCoker M.f1 mu (fwd (c, k)).2 at he
    rw [hsnd] at he
    have hs (a : K.carrier) : ∃ k' : KerSub M.f1,
        k'.1 = E.smul a k.1 ∧ M.f2 k' = smulCoker M.f1 a (M.f2 k) :=
      ⟨_, rfl, M.f2_smul a k⟩
    obtain ⟨u, hu, hf⟩ := hs lam
    obtain ⟨v, hv, hg⟩ := hs mu
    have h := congrArg (fun q => (M.f2_inv q).1) (hf.trans (he.trans hg.symm))
    rw [M.f2_left_inv, M.f2_left_inv, hu, hv] at h
    exact hl ((scalar_eq E hk h).trans hmu.symm)
  · refine ⟨field3, space3, space3, complete3, 2, bundles, 0, 2, 2, ?_, ?_,
      ⟨(1, 0), ?_⟩, ⟨⟨(0, 1), rfl⟩, ?_⟩, rfl, ?_, ?_⟩
    · change (2 : ZMod 3) ≠ 0
      decide
    · change (2 : ZMod 3) ≠ 1
      decide
    · change ((1, 0) : ZMod 3 × ZMod 3) ≠ 0
      decide
    · change ((0, 1) : ZMod 3 × ZMod 3) ≠ 0
      decide
    · change (2 : ℤ) ≠ 0
      decide
    · change (0 : ℤ) ≠ 2
      decide

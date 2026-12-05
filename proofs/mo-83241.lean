import OMAStatements.S_mo_83241
import Mathlib

open OMA.S_mo_83241

namespace OMA.Aux83241

lemma add_pow_p (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (R : Type) [CommRing R]
    [Algebra k R] (x y : R) : (x + y) ^ p = x ^ p + y ^ p := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  · have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
    exact add_pow_char x y p

def pe (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] : PointsEquiv k p where
  equiv R _ _ :=
    { toFun := fun x => ⟨1 + x.val, by rw [add_pow_p k p R, one_pow, x.2, add_zero]⟩
      invFun := fun y => ⟨y.val - 1, by
        have h := add_pow_p k p R (y.val - 1) 1
        rw [sub_add_cancel, y.2, one_pow] at h
        linear_combination (-1 : R) * h⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  natural R S _ _ _ _ f x := by simp

abbrev D := DualNumber (ZMod 2)

def eps0 : Alpha 2 D := ⟨DualNumber.eps, DualNumber.eps_pow_two⟩

lemma zmod2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

lemma formula (E : PointsEquiv (ZMod 2) 2) (R : Type) [CommRing R] [Algebra (ZMod 2) R]
    (x : Alpha 2 R) :
    (E.equiv R x).val = algebraMap (ZMod 2) R (E.equiv D eps0).val.fst
      + algebraMap (ZMod 2) R (E.equiv D eps0).val.snd * x.val := by
  have hx : x.val * x.val = 0 := by rw [← pow_two]; exact x.2
  let φ : D →ₐ[ZMod 2] R :=
    DualNumber.lift ⟨(Algebra.ofId (ZMod 2) R, x.val), hx, fun a => Commute.all _ _⟩
  have hφ : φ DualNumber.eps = x.val := DualNumber.lift_apply_eps _
  have h := E.natural D R φ eps0
  have hx' : (⟨φ eps0.val, by rw [← map_pow, eps0.property, map_zero]⟩ : Alpha 2 R) = x :=
    Subtype.ext hφ
  rw [hx'] at h
  rw [← h]
  exact DualNumber.lift_apply_apply _ _

end OMA.Aux83241

open OMA.Aux83241

theorem OMA.solution : type_of% @OMA.S_mo_83241.main := by
  refine ⟨fun k _ p _ _ => ⟨pe k p⟩, ?_⟩
  rintro ⟨E, hE⟩
  have hf := formula E
  generalize (E.equiv D eps0).val.fst = a at hf
  generalize (E.equiv D eps0).val.snd = b at hf
  have ha1 : a = 1 := by
    apply zmod2
    intro h
    have h0 := hf (ZMod 2) ⟨0, by simp⟩
    have hsq := (E.equiv (ZMod 2) ⟨0, by simp⟩).2
    rw [h0, h] at hsq
    simp at hsq
  have hb1 : b = 1 := by
    apply zmod2
    intro h
    have h1 := hf D eps0
    have h2 := hf D ⟨0, by simp⟩
    rw [h, map_zero, zero_mul] at h1 h2
    have h3 : E.equiv D eps0 = E.equiv D ⟨0, by simp⟩ := Subtype.ext (h1.trans h2.symm)
    have h4 := (E.equiv D).injective h3
    have h5 := congrArg (fun t => TrivSqZeroExt.snd t.val) h4
    simp [eps0] at h5
  have hform : ∀ (R : Type) [CommRing R] [Algebra (ZMod 2) R] (x : Alpha 2 R),
      (E.equiv R x).val = 1 + x.val := by
    intro R _ _ x
    rw [hf R x, ha1, hb1, map_one, one_mul]
  have hx : (DualNumber.eps : DualNumber D) ^ 2 = 0 := DualNumber.eps_pow_two
  have hy : (TrivSqZeroExt.inl DualNumber.eps : DualNumber D) ^ 2 = 0 := by
    rw [TrivSqZeroExt.inl_pow, DualNumber.eps_pow_two, TrivSqZeroExt.inl_zero]
  have hz : ((DualNumber.eps : DualNumber D) + TrivSqZeroExt.inl DualNumber.eps) ^ 2 = 0 := by
    rw [add_pow_p (ZMod 2) 2 (DualNumber D), hx, hy, add_zero]
  have h := hE (DualNumber D) ⟨_, hx⟩ ⟨_, hy⟩ ⟨_, hz⟩ rfl
  rw [hform, hform, hform] at h
  have hxy : (DualNumber.eps : DualNumber D) * TrivSqZeroExt.inl DualNumber.eps = 0 := by
    linear_combination (-1 : DualNumber D) * h
  have h5 := congrArg TrivSqZeroExt.snd hxy
  rw [DualNumber.snd_mul] at h5
  simp at h5
  have h6 := congrArg TrivSqZeroExt.snd h5
  simp at h6

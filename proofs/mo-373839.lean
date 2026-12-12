import OMAStatements.S_mo_373839
import Mathlib

open OMA.S_mo_373839

namespace OMA.P_mo_373839

set_option maxHeartbeats 2000000 in
theorem disc_formula (D : Int) (u v : Vec3) :
    binDisc (sliceForm D u v) =
      -27 * D * D * (norm3 D (rev3 (cross3 u v)) * norm3 D (rev3 (cross3 u v))) := by
  simp only [binDisc, sliceForm, norm3, rev3, cross3]
  ring

theorem first_even (a b c : Int) (h : norm3 2 (a, b, c) = 0) : 2 ∣ a := by
  have two : (2 : ZMod 2) = 0 := by decide
  have hc : (a : ZMod 2) * (a : ZMod 2) * (a : ZMod 2) = 0 := by
    simpa only [norm3, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_zero, two, zero_mul, add_zero, sub_zero, mul_zero] using
      congrArg (fun x : Int => (x : ZMod 2)) h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp
  simpa [mul_eq_zero] using hc

theorem rotate_zero (a b c : Int) (h : norm3 2 (2 * a, b, c) = 0) :
    norm3 2 (b, c, a) = 0 := by
  have hr : norm3 2 (2 * a, b, c) = 2 * norm3 2 (b, c, a) := by
    simp only [norm3]
    ring
  rw [hr] at h
  omega

theorem norm_zero_of_measure (n : Nat) (a b c : Int)
    (hn : a.natAbs + b.natAbs + c.natAbs = n)
    (h : norm3 2 (a, b, c) = 0) : (a, b, c) = (0, 0, 0) := by
  induction n using Nat.strong_induction_on generalizing a b c with
  | _ n ih =>
    by_cases hn0 : n = 0
    · have ha : a.natAbs = 0 := by omega
      have hb : b.natAbs = 0 := by omega
      have hc : c.natAbs = 0 := by omega
      simp_all
    · obtain ⟨a', rfl⟩ := first_even a b c h
      have h1 := rotate_zero a' b c h
      obtain ⟨b', rfl⟩ := first_even b c a' h1
      have h2 := rotate_zero b' c a' h1
      obtain ⟨c', rfl⟩ := first_even c a' b' h2
      have h3 := rotate_zero c' a' b' h2
      simp only [Int.natAbs_mul] at hn
      norm_num at hn
      have hlt : a'.natAbs + b'.natAbs + c'.natAbs < n := by omega
      have hz := ih _ hlt a' b' c' rfl h3
      have ha := congrArg Prod.fst hz
      have hb := congrArg (fun u : Vec3 => u.2.1) hz
      have hc := congrArg (fun u : Vec3 => u.2.2) hz
      simp_all

theorem norm_zero (u : Vec3) : norm3 2 u = 0 ↔ u = (0, 0, 0) := by
  rcases u with ⟨a, b, c⟩
  constructor
  · exact norm_zero_of_measure _ a b c rfl
  · rintro h
    rw [h]
    decide

theorem det_cross (A : Mat3) :
    det3 A = A.c3.1 * (cross3 A.c1 A.c2).1 +
      A.c3.2.1 * (cross3 A.c1 A.c2).2.1 +
      A.c3.2.2 * (cross3 A.c1 A.c2).2.2 := by
  simp only [det3, cross3]
  ring

theorem cross_change (p q r s : Int) (u v : Vec3) :
    cross3 (linComb3 p u r v) (linComb3 q u s v) =
      ((p * s - q * r) * (cross3 u v).1,
       (p * s - q * r) * (cross3 u v).2.1,
       (p * s - q * r) * (cross3 u v).2.2) := by
  simp only [cross3, linComb3, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem standard_disc :
    binDisc (sliceForm 2 (1, 0, 0) (0, 1, 0)) = -108 := by decide

end OMA.P_mo_373839

open OMA.P_mo_373839

theorem OMA.solution : type_of% @OMA.S_mo_373839.main := by
  refine ⟨?_, ?_, ⟨norm_zero, ?_⟩, ?_, standard_disc, ?_, ?_⟩
  · intro D u v x y
    constructor
    · simp only [evalCubic, sliceForm, norm3, linComb3]
      ring
    · simp only [norm3, mulRing]
      ring
  · intro D u v _
    exact disc_formula D u v
  · intro A hA
    dsimp only
    constructor
    · intro hm
      have hz := (norm_zero _).mp hm
      have hw : cross3 A.c1 A.c2 = (0, 0, 0) := by
        have hr := congrArg rev3 hz
        exact hr
      have hd : det3 A = 0 := by simp [det_cross, hw]
      rcases hA with h | h <;> omega
    · rw [disc_formula, standard_disc]
      norm_num
  · intro D p q r s u v h _ _ _ _
    rw [disc_formula, disc_formula, cross_change]
    rcases h with h | h <;> rw [h] <;> simp only [norm3, rev3] <;> ring
  · refine ⟨⟨(1, 0, 0), (0, 0, 1), (0, -1, 0)⟩, ?_, ?_, ?_⟩
    · left
      decide
    · decide
    · decide
  · refine ⟨⟨(0, 1, 0), (0, 0, 1), (1, 0, 0)⟩, ?_, ?_, ?_⟩
    · left
      decide
    · decide
    · intro x y
      refine ⟨x * x * x + 2 * y * y * y, ?_⟩
      simp [evalCubic, sliceForm, norm3]
      ring

import OMAStatements.S_mo_408102
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_408102

namespace OMA.P_mo_408102

lemma blowupPair (n c : Int) : pair (antiCan n c) blowupRay = c - 1 := by
  unfold pair antiCan blowupRay
  ring

lemma secantPair (n c r : Int) :
    pair (antiCan n c) (secantRay r) = n + 1 - (c - 1) * r := by
  unfold pair antiCan secantRay
  ring

lemma cone (r : Int) (C : CurveClass) :
    (0 ≤ pair hyperplane C ∧ 0 ≤ pair (nefBoundary r) C) ↔
    ∃ p q : Int, 0 ≤ p ∧ 0 ≤ q ∧
      C.d = p * (secantRay r).d + q * blowupRay.d ∧
      C.m = p * (secantRay r).m + q * blowupRay.m := by
  simp only [pair, hyperplane, nefBoundary, secantRay, blowupRay, one_mul,
    zero_mul, mul_one, mul_zero, add_zero, neg_one_mul, mul_neg_one]
  constructor
  · rintro ⟨hd, hm⟩
    refine ⟨C.d, r * C.d - C.m, hd, by omega, rfl, ?_⟩
    rw [mul_comm C.d r]
    omega
  · rintro ⟨p, q, hp, hq, hd, hm⟩
    rw [mul_comm p r] at hm
    rw [hd]
    exact ⟨hp, by omega⟩

lemma volume (r : Int) :
    tripleInt r (nefBoundary r) (nefBoundary r) (nefBoundary r) =
      r * (r - 1) * (r - 1) := by
  unfold tripleInt nefBoundary
  ring

lemma contractedPlane (r : Int) (D : DivClass) :
    tripleInt r (nefBoundary r) planeTransform D = 0 := by
  unfold tripleInt nefBoundary planeTransform
  ring

lemma planeDegree (r : Int) :
    tripleInt r planeTransform planeTransform hyperplane = 1 - r := by
  unfold tripleInt planeTransform hyperplane
  ring

end OMA.P_mo_408102

open OMA.P_mo_408102

theorem OMA.solution : type_of% @OMA.S_mo_408102.main := by
  refine ⟨⟨cone, ?_, ?_, ?_⟩, ⟨volume, contractedPlane, planeDegree⟩, ?_, ?_, ?_⟩
  · intro n c hc
    rw [blowupPair]
    omega
  · intro n c r
    rw [secantPair]
    omega
  · intro n c r h
    rw [secantPair]
    omega
  · refine ⟨by norm_num [secantPair], by norm_num [volume], ?_⟩
    exact contractedPlane 1
  · intro r hr
    rcases hr with rfl | rfl <;> norm_num [secantPair, volume, planeDegree]
  · intro r hr
    rw [secantPair]
    constructor <;> omega

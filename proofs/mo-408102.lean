import OMAStatements.S_mo_408102
import Mathlib.Tactic

/-
Crux:
  ∀ (r : Int) (C : CurveClass),
    (0 ≤ pair hyperplane C ∧ 0 ≤ pair (nefBoundary r) C) ↔
    ∃ p q : Int, 0 ≤ p ∧ 0 ≤ q ∧
      C.d = p * (secantRay r).d + q * blowupRay.d ∧
      C.m = p * (secantRay r).m + q * blowupRay.m
-/

open OMA.S_mo_408102

theorem OMA.solution : type_of% @OMA.S_mo_408102.main := by
  have cone (r : Int) (C : CurveClass) :
      (0 ≤ pair hyperplane C ∧ 0 ≤ pair (nefBoundary r) C) ↔
      ∃ p q : Int, 0 ≤ p ∧ 0 ≤ q ∧
        C.d = p * (secantRay r).d + q * blowupRay.d ∧
        C.m = p * (secantRay r).m + q * blowupRay.m := by
    rcases C with ⟨d, m⟩
    simp only [pair, hyperplane, nefBoundary, secantRay, blowupRay, one_mul, zero_mul,
      mul_one, mul_zero, add_zero, neg_mul, mul_neg]
    constructor
    · rintro ⟨hd, hm⟩
      refine ⟨d, r * d - m, hd, by omega, rfl, ?_⟩
      rw [mul_comm d r]
      omega
    · rintro ⟨p, q, hp, hq, hd, hm⟩
      subst p
      rw [mul_comm d r] at hm
      exact ⟨hp, by omega⟩
  have antiSecant (n c r : Int) :
      pair (antiCan n c) (secantRay r) = n + 1 - (c - 1) * r := by
    simp [pair, antiCan, secantRay]
    ring
  have nefCube (r : Int) :
      tripleInt r (nefBoundary r) (nefBoundary r) (nefBoundary r) =
        r * (r - 1) * (r - 1) := by
    simp [tripleInt, nefBoundary]
    ring
  have nefPlane (r : Int) (D : DivClass) :
      tripleInt r (nefBoundary r) planeTransform D = 0 := by
    simp [tripleInt, nefBoundary, planeTransform]
    ring
  have planeSquare (r : Int) :
      tripleInt r planeTransform planeTransform hyperplane = 1 - r := by
    simp [tripleInt, planeTransform, hyperplane]
  refine ⟨⟨cone, ?_, ?_, ?_⟩, ⟨nefCube, nefPlane, planeSquare⟩, ⟨?_, ?_, ?_⟩⟩
  · intro n c hc
    simp [pair, antiCan, blowupRay]
    omega
  · intro n c r
    rw [antiSecant]
    omega
  · intro n c r hr
    rw [antiSecant]
    omega
  · refine ⟨by norm_num [antiSecant], by norm_num [nefCube], ?_⟩
    intro D
    exact nefPlane 1 D
  · intro r hr
    rcases hr with rfl | rfl <;> norm_num [antiSecant, nefCube, planeSquare]
  · intro r hr
    rw [antiSecant]
    constructor
    · omega
    · intro h
      omega

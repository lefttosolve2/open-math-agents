import OMAStatements.S_mo_408102

namespace OMA.P_mo_408102

open OMA.S_mo_408102

/-! ### Part 1: Cone duality and `K_Z`-negativity criterion -/

private theorem cone_and_anticanonical :
    (∀ r : Int, ∀ C : CurveClass,
      (0 ≤ pair hyperplane C ∧ 0 ≤ pair (nefBoundary r) C) ↔
      ∃ p q : Int, 0 ≤ p ∧ 0 ≤ q ∧
        C.d = p * (secantRay r).d + q * blowupRay.d ∧
        C.m = p * (secantRay r).m + q * blowupRay.m) ∧
    (∀ n c : Int, 2 ≤ c → 0 < pair (antiCan n c) blowupRay) ∧
    (∀ n c r : Int, 0 < pair (antiCan n c) (secantRay r) ↔ (c - 1) * r < n + 1) ∧
    (∀ n c r : Int, n + 1 ≤ (c - 1) * r → pair (antiCan n c) (secantRay r) ≤ 0) := by
  refine ⟨fun r C => ?_, fun n c hc => ?_, fun n c r => ?_, fun n c r h => ?_⟩
  · constructor
    · rintro ⟨hd, hnef⟩
      unfold pair hyperplane at hd
      unfold pair nefBoundary at hnef
      dsimp only at hd hnef
      refine ⟨C.d, r * C.d - C.m, ?_, ?_, ?_, ?_⟩
      · omega
      · omega
      · unfold secantRay blowupRay
        dsimp only
        omega
      · unfold secantRay blowupRay
        dsimp only
        have hcomm : C.d * r = r * C.d := Int.mul_comm C.d r
        omega
    · rintro ⟨p, q, hp, hq, hd, hm⟩
      unfold secantRay blowupRay at hd hm
      dsimp only at hd hm
      have hd' : C.d = p := by omega
      unfold pair hyperplane nefBoundary
      dsimp only
      have hcomm : r * p = p * r := Int.mul_comm r p
      rw [hd', hm]
      omega
  · unfold pair antiCan blowupRay
    dsimp only
    omega
  · unfold pair antiCan secantRay
    dsimp only
    rw [Int.mul_one, Int.neg_mul]
    omega
  · unfold pair antiCan secantRay
    dsimp only
    rw [Int.mul_one, Int.neg_mul]
    omega

/-! ### Part 2: Exact cubic intersection identities on `Z_r = Bl_{C_r} P^3` -/

private theorem triple_intersections :
    (∀ r : Int,
      tripleInt r (nefBoundary r) (nefBoundary r) (nefBoundary r) = r * (r - 1) * (r - 1)) ∧
    (∀ r : Int, ∀ D : DivClass,
      tripleInt r (nefBoundary r) planeTransform D = 0) ∧
    (∀ r : Int,
      tripleInt r planeTransform planeTransform hyperplane = 1 - r) := by
  refine ⟨fun r => ?_, fun r D => ?_, fun r => ?_⟩
  · unfold tripleInt nefBoundary
    dsimp only
    have h1 : r * (-1) * (-1) = r := by omega
    have h2 : (-1) * r * (-1) = r := by omega
    have h3 : (-1) * (-1) * r = r := by omega
    have h4 : (-1 : Int) * (-1) * (-1) = -1 := rfl
    rw [h1, h2, h3, h4]
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.mul_neg]
    omega
  · unfold tripleInt nefBoundary planeTransform
    dsimp only
    have h1 : r * (-1) * D.e = -(r * D.e) := by
      rw [Int.mul_neg, Int.mul_one, Int.neg_mul]
    have h2 : (-1) * 1 * D.e = -D.e := by
      rw [Int.neg_mul, Int.one_mul, Int.neg_mul, Int.one_mul]
    have h3 : (-1) * (-1) * D.h = D.h := by
      change 1 * D.h = D.h
      exact Int.one_mul D.h
    have h4 : (-1) * (-1) * D.e = D.e := by
      change 1 * D.e = D.e
      exact Int.one_mul D.e
    rw [h1, h2, h3, h4]
    simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.mul_neg, Int.mul_assoc]
    omega
  · unfold tripleInt planeTransform hyperplane
    dsimp only
    omega

/-! ### Part 3: Explicit trichotomy on `Z_r = Bl_{C_r} P^3` -/

private theorem explicit_trichotomy :
    (0 < pair (antiCan 3 2) (secantRay 1) ∧
     tripleInt 1 (nefBoundary 1) (nefBoundary 1) (nefBoundary 1) = 0 ∧
     ∀ D : DivClass, tripleInt 1 (nefBoundary 1) (nefBoundary 1) D = 0) ∧
    (∀ r : Int, (r = 2 ∨ r = 3) →
     0 < pair (antiCan 3 2) (secantRay r) ∧
     0 < tripleInt r (nefBoundary r) (nefBoundary r) (nefBoundary r) ∧
     tripleInt r planeTransform planeTransform hyperplane < 0) ∧
    (∀ r : Int, 4 ≤ r →
     pair (antiCan 3 2) (secantRay r) ≤ 0 ∧
     (5 ≤ r → pair (antiCan 3 2) (secantRay r) < 0)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · decide
  · rfl
  · intro D
    exact triple_intersections.2.1 1 D
  · intro r hr
    rcases hr with rfl | rfl
    · exact ⟨by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide⟩
  · intro r hr
    unfold pair antiCan secantRay
    dsimp only
    constructor
    · omega
    · intro hr5
      omega

end OMA.P_mo_408102

open OMA.S_mo_408102 OMA.P_mo_408102 in
theorem OMA.solution : type_of% @OMA.S_mo_408102.main :=
  ⟨cone_and_anticanonical,
   triple_intersections,
   explicit_trichotomy⟩

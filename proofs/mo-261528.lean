import OMAStatements.S_mo_261528

namespace OMA.P_mo_261528

open OMA.S_mo_261528

private lemma mul_swap4 (w x y z : Int) : w * x * (y * z) = w * y * (x * z) := by
  rw [Int.mul_assoc w x (y * z), ← Int.mul_assoc x y z, Int.mul_comm x y,
      Int.mul_assoc y x z, ← Int.mul_assoc w y (x * z)]

private lemma plucker_relation_4 (u1 u2 u3 u4 v1 v2 v3 v4 : Int) :
    (u1 * v2 - u2 * v1) * (u3 * v4 - u4 * v3) -
      (u1 * v3 - u3 * v1) * (u2 * v4 - u4 * v2) +
      (u1 * v4 - u4 * v1) * (u2 * v3 - u3 * v2) = 0 := by
  simp only [Int.sub_mul, Int.mul_sub]
  have h1 : u1 * v2 * (u3 * v4) = u1 * u3 * (v2 * v4) := mul_swap4 u1 v2 u3 v4
  have h2 : u1 * v2 * (u4 * v3) = u1 * u4 * (v2 * v3) := mul_swap4 u1 v2 u4 v3
  have h3 : u2 * v1 * (u3 * v4) = u2 * u3 * (v1 * v4) := mul_swap4 u2 v1 u3 v4
  have h4 : u2 * v1 * (u4 * v3) = u2 * u4 * (v1 * v3) := mul_swap4 u2 v1 u4 v3
  have h5 : u1 * v3 * (u2 * v4) = u1 * u2 * (v3 * v4) := mul_swap4 u1 v3 u2 v4
  have h6 : u1 * v3 * (u4 * v2) = u1 * u4 * (v2 * v3) := by
    rw [mul_swap4 u1 v3 u4 v2, Int.mul_comm v3 v2]
  have h7 : u3 * v1 * (u2 * v4) = u2 * u3 * (v1 * v4) := by
    rw [mul_swap4 u3 v1 u2 v4, Int.mul_comm u3 u2]
  have h8 : u3 * v1 * (u4 * v2) = u3 * u4 * (v1 * v2) := mul_swap4 u3 v1 u4 v2
  have h9 : u1 * v4 * (u2 * v3) = u1 * u2 * (v3 * v4) := by
    rw [mul_swap4 u1 v4 u2 v3, Int.mul_comm v4 v3]
  have h10 : u1 * v4 * (u3 * v2) = u1 * u3 * (v2 * v4) := by
    rw [mul_swap4 u1 v4 u3 v2, Int.mul_comm v4 v2]
  have h11 : u4 * v1 * (u2 * v3) = u2 * u4 * (v1 * v3) := by
    rw [mul_swap4 u4 v1 u2 v3, Int.mul_comm u4 u2]
  have h12 : u4 * v1 * (u3 * v2) = u3 * u4 * (v1 * v2) := by
    rw [mul_swap4 u4 v1 u3 v2, Int.mul_comm u4 u3, Int.mul_comm v1 v2]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  omega

private lemma sq_eq_sq_int (a b : Int) (h : a * a = b * b) : a = b ∨ a = -b := by
  have h0 : (a - b) * (a + b) = 0 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
    omega
  rcases Int.mul_eq_zero.mp h0 with h1 | h2
  · left; omega
  · right; omega

private lemma sq_eq_zero_int (a : Int) (h : a * a = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h1 <;> exact h1

private lemma klein_branch_identity (p : Plucker4) (hp : OnKleinQuadric p) :
    antiInv p * antiInv p = branchQuad (quotMap p) := by
  rcases p with ⟨p12, p13, p14, p23, p24, p34⟩
  unfold OnKleinQuadric at hp
  unfold antiInv branchQuad quotMap
  dsimp only at hp ⊢
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [Int.mul_comm p34 p12]
  omega

end OMA.P_mo_261528

open OMA.S_mo_261528 OMA.P_mo_261528 in
theorem OMA.solution : type_of% @OMA.S_mo_261528.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: general symplectic orthogonal complement
    intro W omega V halt
    constructor
    · intro v hv w hw
      have h0 : omega v w = 0 := hw v hv
      have h1 : omega w v = -omega v w := halt w v
      rw [h1, h0]
      rfl
    · constructor
      · intro hfix
        constructor
        · intro u v hu hv
          exact (hfix v).mpr hv u hu
        · intro w hw
          exact (hfix w).mp hw
      · rintro ⟨hiso, hmax⟩ w
        constructor
        · exact hmax w
        · intro hw v hv
          exact hiso v w hv hw
  · -- Part 2: concrete k = 1 case G(1, 2) = P^1
    constructor
    · intro v
      unfold omega2
      rw [Int.mul_comm v.2 v.1]
      omega
    · intro v w
      unfold omega2
      exact Int.sub_eq_zero
  · -- Part 3: concrete k = 2 classification G(2, 4) / Z_2 = P^4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩ ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩
      unfold OnKleinQuadric pluckerOf
      dsimp only
      exact plucker_relation_4 u1 u2 u3 u4 v1 v2 v3 v4
    · rintro ⟨p12, p13, p14, p23, p24, p34⟩
      unfold sympSigma
      dsimp only
      rw [Int.neg_neg, Int.neg_neg]
    · rintro ⟨p12, p13, p14, p23, p24, p34⟩ hp
      unfold OnKleinQuadric at hp ⊢
      unfold sympSigma
      dsimp only at hp ⊢
      rw [Int.neg_mul_neg, Int.mul_comm p34 p12]
      exact hp
    · rintro ⟨p12, p13, p14, p23, p24, p34⟩
      unfold sympSigma antiInv
      dsimp only
      constructor
      · intro h
        have h1 : -p34 = p12 := congrArg Plucker4.p12 h
        omega
      · intro h
        have h1 : -p34 = p12 := by omega
        have h2 : -p12 = p34 := by omega
        rw [h1, h2]
    · rintro ⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩ ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩
      rfl
    · exact klein_branch_identity
    · intro p hp
      rw [← klein_branch_identity p hp]
      constructor
      · intro h; rw [h]; rfl
      · exact sq_eq_zero_int (antiInv p)
    · rintro ⟨p12, p13, p14, p23, p24, p34⟩
      unfold quotMap sympSigma
      dsimp only
      have h : -p34 - -p12 = p12 - p34 := by omega
      rw [h]
    · rintro ⟨p12, p13, p14, p23, p24, p34⟩
      unfold antiInv sympSigma
      dsimp only
      omega
    · intro p q hp hq
      constructor
      · intro hqeq
        have hsq : antiInv p * antiInv p = antiInv q * antiInv q := by
          rw [klein_branch_identity p hp, klein_branch_identity q hq, hqeq]
        rcases p with ⟨p12, p13, p14, p23, p24, p34⟩
        rcases q with ⟨q12, q13, q14, q23, q24, q34⟩
        unfold quotMap at hqeq
        dsimp only at hqeq
        have hz0 : p12 - p34 = q12 - q34 := congrArg Prod.fst hqeq
        have hrest := congrArg Prod.snd hqeq
        have hz1 : p13 = q13 := congrArg Prod.fst hrest
        have hrest2 := congrArg Prod.snd hrest
        have hz2 : p14 = q14 := congrArg Prod.fst hrest2
        have hrest3 := congrArg Prod.snd hrest2
        have hz3 : p23 = q23 := congrArg Prod.fst hrest3
        have hz4 : p24 = q24 := congrArg Prod.snd hrest3
        rcases sq_eq_sq_int _ _ hsq with heq | hneg
        · left
          unfold antiInv at heq
          dsimp only at heq
          have hp12 : p12 = q12 := by omega
          have hp34 : p34 = q34 := by omega
          rw [hp12, hz1, hz2, hz3, hz4, hp34]
        · right
          unfold antiInv at hneg
          unfold sympSigma
          dsimp only at hneg ⊢
          have hp12 : p12 = -q34 := by omega
          have hp34 : p34 = -q12 := by omega
          rw [hp12, hz1, hz2, hz3, hz4, hp34]
      · rintro (rfl | rfl)
        · rfl
        · rcases q with ⟨q12, q13, q14, q23, q24, q34⟩
          unfold quotMap sympSigma
          dsimp only
          have h : -q34 - -q12 = q12 - q34 := by omega
          rw [h]
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
      intro h
      have h1 : (-2 : Int) = 1 := congrArg Plucker4.p12 h
      omega

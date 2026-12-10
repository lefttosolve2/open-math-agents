import OMAStatements.S_mo_218908

namespace OMA.P_mo_218908

open OMA.S_mo_218908

private lemma neg_unique_ring {R : Type} (Rg : RingData R) (hR : IsCommRing Rg) (x y : R)
    (h : Rg.add x y = Rg.zero) : y = Rg.neg x := by
  have h1 : Rg.add (Rg.neg x) (Rg.add x y) = Rg.add (Rg.neg x) Rg.zero := congrArg (Rg.add (Rg.neg x)) h
  rw [← hR.1, hR.2.2.2.1 (Rg.neg x) x, hR.2.2.2.2.1, hR.2.1, hR.2.2.1] at h1
  exact h1

private lemma neg_zero_ring {R : Type} (Rg : RingData R) (hR : IsCommRing Rg) :
    Rg.neg Rg.zero = Rg.zero :=
  (neg_unique_ring Rg hR Rg.zero Rg.zero (hR.2.1 Rg.zero)).symm

private lemma neg_neg_ring {R : Type} (Rg : RingData R) (hR : IsCommRing Rg) (x : R) :
    Rg.neg (Rg.neg x) = x := by
  symm
  apply neg_unique_ring Rg hR (Rg.neg x) x
  rw [hR.2.2.2.1, hR.2.2.2.2.1]

private lemma zero_mul_ring {R : Type} (Rg : RingData R) (hR : IsCommRing Rg) (x : R) :
    Rg.mul Rg.zero x = Rg.zero := by
  rw [hR.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.1]

private lemma mul_one_ring {R : Type} (Rg : RingData R) (hR : IsCommRing Rg) (x : R) :
    Rg.mul x Rg.one = x := by
  rw [hR.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.1]

private lemma neg_mul_ring {R : Type} (Rg : RingData R) (hR : IsCommRing Rg) (x y : R) :
    Rg.mul (Rg.neg x) y = Rg.neg (Rg.mul x y) := by
  apply neg_unique_ring Rg hR (Rg.mul x y)
  rw [← hR.2.2.2.2.2.2.2.2.2, hR.2.2.2.2.1, zero_mul_ring Rg hR y]

private lemma mul_neg_ring {R : Type} (Rg : RingData R) (hR : IsCommRing Rg) (x y : R) :
    Rg.mul x (Rg.neg y) = Rg.neg (Rg.mul x y) := by
  rw [hR.2.2.2.2.2.2.2.2.1, neg_mul_ring Rg hR y x, hR.2.2.2.2.2.2.2.2.1]

private lemma fDual_dx {R : Type} (Rg : RingData R) (hR : IsCommRing Rg) (x y : R) :
    (fDual Rg (x, Rg.one) (y, Rg.zero)).2 =
      Rg.neg (Rg.add (Rg.add (Rg.mul x x) (Rg.mul x x)) (Rg.mul x x)) := by
  unfold fDual dualAdd dualMul dualNeg
  dsimp only
  rw [hR.2.2.2.2.2.2.2.1, zero_mul_ring Rg hR y, hR.2.1, hR.2.1]
  rw [mul_one_ring Rg hR x, hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.1]
  rw [hR.2.2.2.2.2.2.2.2.1 x (Rg.add x x), hR.2.2.2.2.2.2.2.2.2 x x x]

private lemma fDual_dy {R : Type} (Rg : RingData R) (hR : IsCommRing Rg) (x y : R) :
    (fDual Rg (x, Rg.zero) (y, Rg.one)).2 = Rg.add y y := by
  unfold fDual dualAdd dualMul dualNeg
  dsimp only
  rw [mul_one_ring Rg hR y, hR.2.2.2.2.2.2.1]
  rw [hR.2.2.2.2.2.2.2.1, zero_mul_ring Rg hR x, hR.2.1]
  rw [hR.2.2.2.2.2.2.2.1, zero_mul_ring Rg hR (Rg.mul x x), hR.2.1]
  rw [neg_zero_ring Rg hR, hR.2.2.1]

private lemma neg_cube_ring {R : Type} (Rg : RingData R) (hR : IsCommRing Rg) (a : R) :
    Rg.neg (Rg.mul (Rg.neg a) (Rg.mul (Rg.neg a) (Rg.neg a))) = Rg.mul a (Rg.mul a a) := by
  rw [neg_mul_ring Rg hR a (Rg.neg a), mul_neg_ring Rg hR a a, neg_neg_ring Rg hR]
  rw [neg_mul_ring Rg hR a (Rg.mul a a), neg_neg_ring Rg hR]

end OMA.P_mo_218908

open OMA.S_mo_218908 OMA.P_mo_218908 in
theorem OMA.solution : type_of% @OMA.S_mo_218908.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: characteristic-0 generic smoothness contrast over Z
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      unfold fDual dualAdd dualMul dualNeg intRing
      dsimp only
      constructor
      · rw [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_one, Int.one_mul]
        rw [Int.mul_add]
        omega
      · rw [Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.mul_zero,
            Int.zero_mul, Int.add_zero, Int.neg_zero, Int.add_zero]
        omega
    · intro x y
      constructor
      · rintro ⟨hx, hy⟩
        have hx2 : x * x = 0 := by omega
        have hx0 : x = 0 := by rcases Int.mul_eq_zero.mp hx2 with h | h <;> exact h
        exact ⟨hx0, by omega⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    · intro t0 x y ht0 hf ⟨hx, hy⟩
      have hx2 : x * x = 0 := by omega
      have hx0 : x = 0 := by rcases Int.mul_eq_zero.mp hx2 with h | h <;> exact h
      have hy0 : y = 0 := by omega
      rw [hx0, hy0] at hf
      unfold fMap intRing at hf
      dsimp only at hf
      omega
  · -- Part 2: characteristic-3 quasi-elliptic counterexample
    constructor
    · intro R Rg hR hchar3
      refine ⟨?_, ?_, ?_⟩
      · intro x y
        exact ⟨by rw [fDual_dx Rg hR x y, hchar3 (Rg.mul x x), neg_zero_ring Rg hR],
               fDual_dy Rg hR x y⟩
      · intro h10 hneg
        apply h10
        have h1 := congrArg Rg.neg hneg
        rw [neg_neg_ring Rg hR, neg_zero_ring Rg hR] at h1
        exact h1
      · intro a
        refine ⟨?_, ?_, ?_⟩
        · unfold fMap
          rw [zero_mul_ring Rg hR Rg.zero, hR.2.1, neg_cube_ring Rg hR a]
        · rw [fDual_dx Rg hR (Rg.neg a) Rg.zero, hchar3 _, neg_zero_ring Rg hR]
        · rw [fDual_dy Rg hR (Rg.neg a) Rg.zero, hR.2.1]
    · intro h
      have h0 : ∀ a b c : Fin 3,
          (a * a * c + (a * b + b * a) * b + (a * c + b * b + c * a) * a) = 0 := by decide
      have hv : cubeCoeff2F3 h = 0 := h0 (h 0) (h 1) (h 2)
      exact ⟨hv, by rw [hv]; decide⟩
  · -- Part 3: characteristic-2 quasi-elliptic counterexample
    constructor
    · intro R Rg hR hchar2
      refine ⟨?_, ?_⟩
      · intro x y
        constructor
        · rw [fDual_dx Rg hR x y, hchar2 (Rg.mul x x), hR.2.1]
        · rw [fDual_dy Rg hR x y, hchar2 y]
      · intro b
        refine ⟨?_, ?_, ?_⟩
        · unfold fMap
          rw [zero_mul_ring Rg hR _, neg_zero_ring Rg hR, hR.2.2.1]
        · rw [fDual_dx Rg hR Rg.zero b, zero_mul_ring Rg hR _, hchar2 _, hR.2.1, neg_zero_ring Rg hR]
        · rw [fDual_dy Rg hR Rg.zero b, hchar2 b]
    · intro h
      have h0 : ∀ a b c d : Fin 2, a * d + b * c + c * b + d * a = 0 := by decide
      have hv : sqCoeff3F2 h = 0 := h0 (h 0) (h 1) (h 2) (h 3)
      exact ⟨hv, by rw [hv]; decide⟩

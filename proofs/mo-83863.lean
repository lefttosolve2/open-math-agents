import OMAStatements.S_mo_83863
import Mathlib

theorem OMA.m2assoc {R : Type*} [CommRing R] (A B C : R × R × R × R) :
    OMA.S_mo_83863.mat2Mul (OMA.S_mo_83863.mat2Mul A B) C =
      OMA.S_mo_83863.mat2Mul A (OMA.S_mo_83863.mat2Mul B C) := by
  obtain ⟨a0, a1, a2, a3⟩ := A
  obtain ⟨b0, b1, b2, b3⟩ := B
  obtain ⟨c0, c1, c2, c3⟩ := C
  simp only [OMA.S_mo_83863.mat2Mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem OMA.m2onemul {R : Type*} [CommRing R] (A : R × R × R × R) :
    OMA.S_mo_83863.mat2Mul (1, 0, 0, 1) A = A := by
  obtain ⟨a0, a1, a2, a3⟩ := A
  simp only [OMA.S_mo_83863.mat2Mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem OMA.m2mulone {R : Type*} [CommRing R] (A : R × R × R × R) :
    OMA.S_mo_83863.mat2Mul A (1, 0, 0, 1) = A := by
  obtain ⟨a0, a1, a2, a3⟩ := A
  simp only [OMA.S_mo_83863.mat2Mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem OMA.m2det {R : Type*} [CommRing R] (A B : R × R × R × R) :
    OMA.S_mo_83863.mat2Det (OMA.S_mo_83863.mat2Mul A B) =
      OMA.S_mo_83863.mat2Det A * OMA.S_mo_83863.mat2Det B := by
  obtain ⟨a0, a1, a2, a3⟩ := A
  obtain ⟨b0, b1, b2, b3⟩ := B
  simp only [OMA.S_mo_83863.mat2Mul, OMA.S_mo_83863.mat2Det]
  ring

theorem OMA.m2tr {R : Type*} [CommRing R] (A B : R × R × R × R) :
    OMA.S_mo_83863.mat2Trace (OMA.S_mo_83863.mat2Mul A B) =
      OMA.S_mo_83863.mat2Trace (OMA.S_mo_83863.mat2Mul B A) := by
  obtain ⟨a0, a1, a2, a3⟩ := A
  obtain ⟨b0, b1, b2, b3⟩ := B
  simp only [OMA.S_mo_83863.mat2Mul, OMA.S_mo_83863.mat2Trace]
  ring

theorem OMA.phimul {R : Type*} [CommRing R] (φ : R → R)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (hmul : ∀ a b, φ (a * b) = φ a * φ b)
    (M N : R × R × R × R) :
    (φ (OMA.S_mo_83863.mat2Mul M N).1, φ (OMA.S_mo_83863.mat2Mul M N).2.1,
      φ (OMA.S_mo_83863.mat2Mul M N).2.2.1, φ (OMA.S_mo_83863.mat2Mul M N).2.2.2) =
    OMA.S_mo_83863.mat2Mul (φ M.1, φ M.2.1, φ M.2.2.1, φ M.2.2.2)
      (φ N.1, φ N.2.1, φ N.2.2.1, φ N.2.2.2) := by
  obtain ⟨a0, a1, a2, a3⟩ := M
  obtain ⟨b0, b1, b2, b3⟩ := N
  simp only [OMA.S_mo_83863.mat2Mul, hadd, hmul]

theorem OMA.phizero {R : Type*} [CommRing R] (φ : R → R)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) : φ 0 = 0 := by
  have h := hadd 0 0
  simp only [add_zero] at h
  linear_combination -h

theorem OMA.phineg {R : Type*} [CommRing R] (φ : R → R)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (a : R) : φ (-a) = -φ a := by
  have h := hadd a (-a)
  rw [add_neg_cancel, OMA.phizero φ hadd] at h
  linear_combination -h

theorem OMA.phisub {R : Type*} [CommRing R] (φ : R → R)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (a b : R) : φ (a - b) = φ a - φ b := by
  rw [sub_eq_add_neg, hadd, OMA.phineg φ hadd, ← sub_eq_add_neg]

theorem OMA.solution : type_of% @OMA.S_mo_83863.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ f g
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z
      obtain ⟨a0, a1, a2, a3⟩ := x
      obtain ⟨b0, b1, b2, b3⟩ := y
      obtain ⟨c0, c1, c2, c3⟩ := z
      simp only [OMA.S_mo_83863.quatMul, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · simp only [OMA.S_mo_83863.quatMul, Prod.mk.injEq]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_⟩⟩ <;> ring
    · intro x y
      obtain ⟨a0, a1, a2, a3⟩ := x
      obtain ⟨b0, b1, b2, b3⟩ := y
      simp only [OMA.S_mo_83863.quatMul, OMA.S_mo_83863.quatConj, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · intro x
      obtain ⟨a0, a1, a2, a3⟩ := x
      simp only [OMA.S_mo_83863.quatMul, OMA.S_mo_83863.quatTrace,
        OMA.S_mo_83863.quatNorm, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · intro x y
      obtain ⟨a0, a1, a2, a3⟩ := x
      obtain ⟨b0, b1, b2, b3⟩ := y
      simp only [OMA.S_mo_83863.quatMul, OMA.S_mo_83863.quatNorm]
      ring
    · simp only [OMA.S_mo_83863.quatMul, OMA.S_mo_83863.quatTrace]
      ring
  · intro R _ u v g
    simp only [OMA.S_mo_83863.quatMul, OMA.S_mo_83863.quatTrace]
    constructor <;> ring
  · intro R _ f s
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [OMA.S_mo_83863.splitHom, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · intro x y
      obtain ⟨a0, a1, a2, a3⟩ := x
      obtain ⟨b0, b1, b2, b3⟩ := y
      simp only [OMA.S_mo_83863.quatMul, OMA.S_mo_83863.splitHom,
        OMA.S_mo_83863.mat2Mul, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · intro x
      obtain ⟨a0, a1, a2, a3⟩ := x
      simp only [OMA.S_mo_83863.splitHom, OMA.S_mo_83863.mat2Trace,
        OMA.S_mo_83863.quatTrace]
      ring
    · intro x
      obtain ⟨a0, a1, a2, a3⟩ := x
      simp only [OMA.S_mo_83863.splitHom, OMA.S_mo_83863.mat2Det,
        OMA.S_mo_83863.quatNorm]
      ring
  · intro R _ P Q φ hPQ hQP h1 hadd hmul
    have h0 := OMA.phizero φ hadd
    refine ⟨?_, ?_, ?_⟩
    · simp only [OMA.S_mo_83863.twistedConj, h0, h1]
      rw [OMA.m2mulone, hPQ]
    · intro M N hM hN
      constructor
      · have hM' := hM
        have hN' := hN
        simp only [OMA.S_mo_83863.twistedConj] at hM' hN' ⊢
        rw [OMA.phimul φ hadd hmul]
        conv_rhs => rw [← hM', ← hN']
        simp only [OMA.m2assoc]
        rw [← OMA.m2assoc Q P, hQP, OMA.m2onemul]
      · obtain ⟨m0, m1, m2, m3⟩ := M
        obtain ⟨n0, n1, n2, n3⟩ := N
        simp only [OMA.S_mo_83863.twistedConj] at hM hN ⊢
        simp only [hadd]
        obtain ⟨p0, p1, p2, p3⟩ := P
        obtain ⟨q0, q1, q2, q3⟩ := Q
        simp only [OMA.S_mo_83863.mat2Mul, Prod.mk.injEq] at hM hN ⊢
        obtain ⟨hM0, hM1, hM2, hM3⟩ := hM
        obtain ⟨hN0, hN1, hN2, hN3⟩ := hN
        refine ⟨?_, ?_, ?_, ?_⟩
        · linear_combination hM0 + hN0
        · linear_combination hM1 + hN1
        · linear_combination hM2 + hN2
        · linear_combination hM3 + hN3
    · intro M hM
      simp only [OMA.S_mo_83863.twistedConj] at hM
      constructor
      · have e : OMA.S_mo_83863.mat2Trace M = OMA.S_mo_83863.mat2Trace
            (φ M.1, φ M.2.1, φ M.2.2.1, φ M.2.2.2) := by
          conv_lhs => rw [← hM]
          rw [OMA.m2tr, ← OMA.m2assoc, hQP, OMA.m2onemul]
        conv_rhs => rw [e]
        simp only [OMA.S_mo_83863.mat2Trace, hadd]
      · have hd : OMA.S_mo_83863.mat2Det P * OMA.S_mo_83863.mat2Det Q = 1 := by
          rw [← OMA.m2det, hPQ]
          simp [OMA.S_mo_83863.mat2Det]
        have e : OMA.S_mo_83863.mat2Det M = OMA.S_mo_83863.mat2Det
            (φ M.1, φ M.2.1, φ M.2.2.1, φ M.2.2.2) := by
          conv_lhs => rw [← hM]
          rw [OMA.m2det, OMA.m2det]
          linear_combination (OMA.S_mo_83863.mat2Det
            (φ M.1, φ M.2.1, φ M.2.2.1, φ M.2.2.2)) * hd
        conv_rhs => rw [e]
        simp only [OMA.S_mo_83863.mat2Det, OMA.phisub φ hadd, hmul]
  · intro R _ σ h1 hadd hmul
    have h0 := OMA.phizero σ hadd
    have hneg := OMA.phineg σ hadd
    refine ⟨?_, ?_⟩
    · intro M
      obtain ⟨a, b, c, d⟩ := M
      simp only [OMA.S_mo_83863.twistedConj, OMA.S_mo_83863.mat2Mul, Prod.mk.injEq]
      constructor
      · rintro ⟨e0, e1, e2, e3⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · linear_combination e0
        · linear_combination -e1
        · linear_combination -e2
        · linear_combination e3
      · rintro ⟨e0, e1, e2, e3⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · linear_combination e0
        · linear_combination -e1
        · linear_combination -e2
        · linear_combination e3
    · intro y f hy hyf
      subst hyf
      refine ⟨?_, ?_⟩
      · intro x w z
        obtain ⟨a0, a1, a2, a3⟩ := x
        obtain ⟨b0, b1, b2, b3⟩ := w
        obtain ⟨c0, c1, c2, c3⟩ := z
        simp only [OMA.S_mo_83863.ramOrderMul, Prod.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
      · intro x w
        dsimp only
        obtain ⟨a0, a1, a2, a3⟩ := x
        obtain ⟨b0, b1, b2, b3⟩ := w
        refine ⟨?_, ?_, ?_⟩
        · simp only [OMA.S_mo_83863.ramOrderMul, OMA.S_mo_83863.mat2Mul, Prod.mk.injEq]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
        · simp only [OMA.S_mo_83863.mat2Det]
          ring
        · intro e0 e1 e2 e3
          simp only at e0 e1 e2 e3
          simp only [OMA.S_mo_83863.twistedConj, OMA.S_mo_83863.mat2Mul, Prod.mk.injEq, hmul,
            hy, e0, e1, e2, e3]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

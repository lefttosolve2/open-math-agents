import OMAStatements.S_mo_83863
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-- All identities are componentwise polynomial identities after destructuring the quadruples. -/
theorem OMA.solution : type_of% @OMA.S_mo_83863.main := by
  open OMA.S_mo_83863 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ f g
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [quatMul] <;> ring
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [quatMul] <;> ring
    · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [quatMul, quatConj] <;> ring
    · rintro ⟨a0, a1, a2, a3⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp only [quatMul, quatTrace, quatNorm] <;> ring
    · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
      simp only [quatMul, quatNorm]
      ring
    · simp only [quatMul, quatTrace]
      ring
  · intro R _ u v g
    simp only [quatMul, quatTrace]
    constructor <;> ring
  · intro R _ f s
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [splitHom] <;> ring
    · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp only [quatMul, splitHom, mat2Mul] <;> ring
    · rintro ⟨a0, a1, a2, a3⟩
      simp only [splitHom, mat2Trace, quatTrace]
      ring
    · rintro ⟨a0, a1, a2, a3⟩
      simp only [splitHom, mat2Det, quatNorm]
      ring
  · intro R _ P Q φ hPQ hQP h1 hadd hmul
    obtain ⟨p1, p2, p3, p4⟩ := P
    obtain ⟨q1, q2, q3, q4⟩ := Q
    simp only [mat2Mul, Prod.mk.injEq] at hPQ hQP
    obtain ⟨e1, e2, e3, e4⟩ := hPQ
    obtain ⟨g1, g2, g3, g4⟩ := hQP
    have h0 : φ 0 = 0 := by
      have := hadd 0 0
      simp only [add_zero] at this
      linear_combination -this
    have hneg : ∀ a, φ (-a) = -φ a := by
      intro a
      have := hadd a (-a)
      rw [add_neg_cancel, h0] at this
      linear_combination -this
    have hsub : ∀ a b, φ (a - b) = φ a - φ b := by
      intro a b
      rw [sub_eq_add_neg, hadd, hneg, ← sub_eq_add_neg]
    refine ⟨?_, ?_, ?_⟩
    · simp only [twistedConj, mat2Mul, h1, h0, Prod.mk.injEq]
      refine ⟨by linear_combination e1, by linear_combination e2, by linear_combination e3,
        by linear_combination e4⟩
    · intro M N hM hN
      constructor
      · conv_rhs => rw [← hM, ← hN]
        obtain ⟨m1, m2, m3, m4⟩ := M
        obtain ⟨n1, n2, n3, n4⟩ := N
        simp only [twistedConj, mat2Mul, hadd, hmul, Prod.mk.injEq]
        refine ⟨by linear_combination -((p1 * (φ m1) * (φ n1) * q1 + p1 * (φ m1) * (φ n2) * q3 + p2 * (φ m3) * (φ n1) * q1 + p2 * (φ m3) * (φ n2) * q3) * g1 + (p1 * (φ m1) * (φ n3) * q1 + p1 * (φ m1) * (φ n4) * q3 + p2 * (φ m3) * (φ n3) * q1 + p2 * (φ m3) * (φ n4) * q3) * g2 + (p1 * (φ m2) * (φ n1) * q1 + p1 * (φ m2) * (φ n2) * q3 + p2 * (φ m4) * (φ n1) * q1 + p2 * (φ m4) * (φ n2) * q3) * g3 + (p1 * (φ m2) * (φ n3) * q1 + p1 * (φ m2) * (φ n4) * q3 + p2 * (φ m4) * (φ n3) * q1 + p2 * (φ m4) * (φ n4) * q3) * g4),
          by linear_combination -((p1 * (φ m1) * (φ n1) * q2 + p1 * (φ m1) * (φ n2) * q4 + p2 * (φ m3) * (φ n1) * q2 + p2 * (φ m3) * (φ n2) * q4) * g1 + (p1 * (φ m1) * (φ n3) * q2 + p1 * (φ m1) * (φ n4) * q4 + p2 * (φ m3) * (φ n3) * q2 + p2 * (φ m3) * (φ n4) * q4) * g2 + (p1 * (φ m2) * (φ n1) * q2 + p1 * (φ m2) * (φ n2) * q4 + p2 * (φ m4) * (φ n1) * q2 + p2 * (φ m4) * (φ n2) * q4) * g3 + (p1 * (φ m2) * (φ n3) * q2 + p1 * (φ m2) * (φ n4) * q4 + p2 * (φ m4) * (φ n3) * q2 + p2 * (φ m4) * (φ n4) * q4) * g4),
          by linear_combination -((p3 * (φ m1) * (φ n1) * q1 + p3 * (φ m1) * (φ n2) * q3 + p4 * (φ m3) * (φ n1) * q1 + p4 * (φ m3) * (φ n2) * q3) * g1 + (p3 * (φ m1) * (φ n3) * q1 + p3 * (φ m1) * (φ n4) * q3 + p4 * (φ m3) * (φ n3) * q1 + p4 * (φ m3) * (φ n4) * q3) * g2 + (p3 * (φ m2) * (φ n1) * q1 + p3 * (φ m2) * (φ n2) * q3 + p4 * (φ m4) * (φ n1) * q1 + p4 * (φ m4) * (φ n2) * q3) * g3 + (p3 * (φ m2) * (φ n3) * q1 + p3 * (φ m2) * (φ n4) * q3 + p4 * (φ m4) * (φ n3) * q1 + p4 * (φ m4) * (φ n4) * q3) * g4),
          by linear_combination -((p3 * (φ m1) * (φ n1) * q2 + p3 * (φ m1) * (φ n2) * q4 + p4 * (φ m3) * (φ n1) * q2 + p4 * (φ m3) * (φ n2) * q4) * g1 + (p3 * (φ m1) * (φ n3) * q2 + p3 * (φ m1) * (φ n4) * q4 + p4 * (φ m3) * (φ n3) * q2 + p4 * (φ m3) * (φ n4) * q4) * g2 + (p3 * (φ m2) * (φ n1) * q2 + p3 * (φ m2) * (φ n2) * q4 + p4 * (φ m4) * (φ n1) * q2 + p4 * (φ m4) * (φ n2) * q4) * g3 + (p3 * (φ m2) * (φ n3) * q2 + p3 * (φ m2) * (φ n4) * q4 + p4 * (φ m4) * (φ n3) * q2 + p4 * (φ m4) * (φ n4) * q4) * g4)⟩
      · conv_rhs => rw [← hM, ← hN]
        obtain ⟨m1, m2, m3, m4⟩ := M
        obtain ⟨n1, n2, n3, n4⟩ := N
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
          simp only [twistedConj, mat2Mul, hadd, hmul] <;> ring
    · intro M hM
      constructor
      · conv_rhs => rw [← hM]
        obtain ⟨m1, m2, m3, m4⟩ := M
        simp only [twistedConj, mat2Mul, mat2Trace, hadd, hmul]
        linear_combination -(φ m1 * g1 + φ m2 * g3 + φ m3 * g2 + φ m4 * g4)
      · conv_rhs => rw [← hM]
        obtain ⟨m1, m2, m3, m4⟩ := M
        simp only [twistedConj, mat2Mul, mat2Det, hadd, hmul, hsub]
        linear_combination -(φ m1 * φ m4 - φ m2 * φ m3) *
          ((p3 * q2 + p4 * q4) * e1 + e4 - (p3 * q1 + p4 * q3) * e2)
  · intro R _ σ h1 hadd hmul
    have h0 : σ 0 = 0 := by
      have := hadd 0 0
      simp only [add_zero] at this
      linear_combination -this
    have hneg : ∀ a, σ (-a) = -σ a := by
      intro a
      have := hadd a (-a)
      rw [add_neg_cancel, h0] at this
      linear_combination -this
    refine ⟨?_, ?_⟩
    · rintro ⟨m1, m2, m3, m4⟩
      simp only [twistedConj, mat2Mul, Prod.mk.injEq]
      constructor
      · rintro ⟨A, B, C, D⟩
        refine ⟨by linear_combination A, by linear_combination -B, by linear_combination -C,
          by linear_combination D⟩
      · rintro ⟨A, B, C, D⟩
        refine ⟨by rw [A]; ring, by rw [B]; ring, by rw [C]; ring, by rw [D]; ring⟩
    · intro y f hy hf
      refine ⟨?_, ?_⟩
      · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [ramOrderMul] <;> ring
      · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
        simp only [ramOrderMul, mat2Mul, mat2Det, twistedConj, Prod.mk.injEq]
        refine ⟨⟨by linear_combination a1 * b2 * hf, by ring, by ring,
          by linear_combination a2 * b1 * hf⟩, by linear_combination -(a1 * a2 * hf), ?_⟩
        intro s0 s1 s2 s3
        simp only [hmul, hy, s0, s1, s2, s3]
        refine ⟨by ring, by ring, by ring, by ring⟩

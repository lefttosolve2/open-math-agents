import OMAStatements.S_mo_83863
import Mathlib

/-!
Everything is a polynomial identity on explicit 4-tuples, checked componentwise by `ring`,
except where hypotheses enter. For twisted conjugation, an invariant matrix M equals
P φ(M) P⁻¹, so after naming the entries of φ(M) the claims reduce to identities modulo
P P⁻¹ = 1 and P⁻¹ P = 1, closed by `linear_combination`. The embedding of the ramified
order uses y² = f.
-/

open OMA.S_mo_83863 in
theorem OMA.solution : type_of% @OMA.S_mo_83863.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ f g e1 ei ej ek
    refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [quatMul] <;> ring
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [ei, quatMul] <;> ring
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [ej, quatMul] <;> ring
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [ei, ej, ek, quatMul] <;> ring
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [ei, ej, quatMul] <;> ring
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [ek, quatMul] <;> ring
    · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [quatConj, quatMul] <;> ring
    · rintro ⟨a0, a1, a2, a3⟩ x2 tr nr
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp only [x2, tr, nr, quatMul, quatTrace, quatNorm] <;> ring
    · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
      simp only [quatNorm, quatMul]
      ring
    · simp only [e1, ei, ej, ek, quatTrace, quatMul]
      ring
  · intro R _ u v g
    constructor <;> simp only [quatTrace, quatMul] <;> ring
  · intro R _ f s
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [splitHom] <;> ring
    · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp only [splitHom, quatMul, mat2Mul] <;> ring
    · rintro ⟨a0, a1, a2, a3⟩
      simp only [mat2Trace, splitHom, quatTrace]
      ring
    · rintro ⟨a0, a1, a2, a3⟩
      simp only [mat2Det, splitHom, quatNorm]
      ring
  · intro R _ P Q φ hPQ hQP h1 hadd hmul
    obtain ⟨p1, p2, p3, p4⟩ := P
    obtain ⟨q1, q2, q3, q4⟩ := Q
    simp only [mat2Mul, Prod.mk.injEq] at hPQ hQP
    obtain ⟨f11, f12, f21, f22⟩ := hPQ
    obtain ⟨h11, h12, h21, h22⟩ := hQP
    have φ0 : φ 0 = 0 := by
      have := hadd 0 0
      rw [add_zero] at this
      linear_combination -this
    have φneg : ∀ a, φ (-a) = -φ a := fun a => by
      have := hadd a (-a)
      rw [add_neg_cancel, φ0] at this
      linear_combination -this
    have φsub : ∀ a b, φ (a - b) = φ a - φ b := fun a b => by
      rw [sub_eq_add_neg, hadd, φneg, ← sub_eq_add_neg]
    refine ⟨?_, fun M N hM hN => ?_, fun M hM => ?_⟩
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · simp only [twistedConj, mat2Mul, h1, φ0]
        linear_combination f11
      · simp only [twistedConj, mat2Mul, h1, φ0]
        linear_combination f12
      · simp only [twistedConj, mat2Mul, h1, φ0]
        linear_combination f21
      · simp only [twistedConj, mat2Mul, h1, φ0]
        linear_combination f22
    · obtain ⟨m1, m2, m3, m4⟩ := M
      obtain ⟨n1, n2, n3, n4⟩ := N
      simp only [twistedConj, mat2Mul, Prod.mk.injEq] at hM hN
      simp only [twistedConj, mat2Mul, hadd, hmul, Prod.mk.injEq]
      generalize φ m1 = x1, φ m2 = x2, φ m3 = x3, φ m4 = x4, φ n1 = y1, φ n2 = y2,
        φ n3 = y3, φ n4 = y4 at hM hN ⊢
      obtain ⟨hM1, hM2, hM3, hM4⟩ := hM
      obtain ⟨hN1, hN2, hN3, hN4⟩ := hN
      subst hM1 hM2 hM3 hM4 hN1 hN2 hN3 hN4
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · linear_combination
          -((p1 * x1 + p2 * x3) * (y1 * q1 + y2 * q3)) * h11
          - ((p1 * x1 + p2 * x3) * (y3 * q1 + y4 * q3)) * h12
          - ((p1 * x2 + p2 * x4) * (y1 * q1 + y2 * q3)) * h21
          - ((p1 * x2 + p2 * x4) * (y3 * q1 + y4 * q3)) * h22
      · linear_combination
          -((p1 * x1 + p2 * x3) * (y1 * q2 + y2 * q4)) * h11
          - ((p1 * x1 + p2 * x3) * (y3 * q2 + y4 * q4)) * h12
          - ((p1 * x2 + p2 * x4) * (y1 * q2 + y2 * q4)) * h21
          - ((p1 * x2 + p2 * x4) * (y3 * q2 + y4 * q4)) * h22
      · linear_combination
          -((p3 * x1 + p4 * x3) * (y1 * q1 + y2 * q3)) * h11
          - ((p3 * x1 + p4 * x3) * (y3 * q1 + y4 * q3)) * h12
          - ((p3 * x2 + p4 * x4) * (y1 * q1 + y2 * q3)) * h21
          - ((p3 * x2 + p4 * x4) * (y3 * q1 + y4 * q3)) * h22
      · linear_combination
          -((p3 * x1 + p4 * x3) * (y1 * q2 + y2 * q4)) * h11
          - ((p3 * x1 + p4 * x3) * (y3 * q2 + y4 * q4)) * h12
          - ((p3 * x2 + p4 * x4) * (y1 * q2 + y2 * q4)) * h21
          - ((p3 * x2 + p4 * x4) * (y3 * q2 + y4 * q4)) * h22
      · ring
      · ring
      · ring
      · ring
    · obtain ⟨m1, m2, m3, m4⟩ := M
      simp only [twistedConj, mat2Mul, Prod.mk.injEq] at hM
      simp only [mat2Trace, mat2Det, hadd, φsub, hmul]
      generalize φ m1 = x1, φ m2 = x2, φ m3 = x3, φ m4 = x4 at hM ⊢
      obtain ⟨hM1, hM2, hM3, hM4⟩ := hM
      subst hM1 hM2 hM3 hM4
      constructor
      · linear_combination -x1 * h11 - x2 * h21 - x3 * h12 - x4 * h22
      · linear_combination -(x1 * x4 - x2 * x3) *
          ((p3 * q2 + p4 * q4) * f11 + f22 - (p3 * q1 + p4 * q3) * f12)
  · intro R _ σ _ _ hσmul
    refine ⟨fun M => ?_, fun y f hy hyf => ⟨?_, fun x w => ?_⟩⟩
    · obtain ⟨m1, m2, m3, m4⟩ := M
      simp only [twistedConj, mat2Mul, Prod.mk.injEq]
      constructor
      · rintro ⟨e1, e2, e3, e4⟩
        exact ⟨by linear_combination e1, by linear_combination -e2, by linear_combination -e3,
          by linear_combination e4⟩
      · rintro ⟨s1, s2, s3, s4⟩
        exact ⟨by linear_combination s1, by linear_combination -s2, by linear_combination -s3,
          by linear_combination s4⟩
    · rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ⟨c0, c1, c2, c3⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [ramOrderMul] <;> ring
    · obtain ⟨x1, x2, x3, x4⟩ := x
      obtain ⟨w1, w2, w3, w4⟩ := w
      intro emb
      refine ⟨?_, ?_, fun s1 s2 s3 s4 => ?_⟩
      · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · simp only [emb, mat2Mul, ramOrderMul]
          linear_combination (x2 * w3) * hyf
        · simp only [emb, mat2Mul, ramOrderMul]
          ring
        · simp only [emb, mat2Mul, ramOrderMul]
          ring
        · simp only [emb, mat2Mul, ramOrderMul]
          linear_combination (x3 * w2) * hyf
      · simp only [emb, mat2Det]
        linear_combination (-(x2 * x3)) * hyf
      · dsimp only at s1 s2 s3 s4
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
          simp only [twistedConj, mat2Mul, emb, hσmul, hy, s1, s2, s3, s4] <;> ring

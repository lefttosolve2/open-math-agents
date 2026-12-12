import OMAStatements.S_mo_513914
import Mathlib

/-!
Parts 1-3 are explicit polynomial identities on 2x2 matrices: entries are compared one
by one and closed with `ring` / `linear_combination`, using `det A = det B = 1`.
For the kernel and stabilizer statements, plugging the matrix units into the action
gives the needed scalar equations. Part 4 (Goursat) is direct group manipulation.
-/

open OMA.S_mo_513914 in
theorem OMA.solution : type_of% @OMA.S_mo_513914.main := by
  have ext4 : ∀ {F : Type} (X Y : Mat2 F), X.a11 = Y.a11 → X.a12 = Y.a12 →
      X.a21 = Y.a21 → X.a22 = Y.a22 → X = Y := by
    intro F X Y h1 h2 h3 h4
    obtain ⟨x1, x2, x3, x4⟩ := X
    obtain ⟨y1, y2, y3, y4⟩ := Y
    dsimp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    rfl
  have sext : ∀ {F : Type} [CommRing F] (A B : SL2 F), A.mat = B.mat → A = B := by
    intro F _ A B h
    obtain ⟨m, hm⟩ := A
    obtain ⟨m', hm'⟩ := B
    dsimp only at h
    subst h
    rfl
  have hdet : ∀ (F : Type) [Field F] (A B : SL2 F) (X : Mat2 F),
      det2 (phiAction A B X) = det2 X := by
    intro F _ A B X
    have hA := A.det_eq_one
    have hB := B.det_eq_one
    simp only [det2] at hA hB
    simp only [phiAction, matMul, matTrans, det2]
    linear_combination ((X.a11 * X.a22 - X.a12 * X.a21) *
      (B.mat.a11 * B.mat.a22 - B.mat.a12 * B.mat.a21)) * hA +
      (X.a11 * X.a22 - X.a12 * X.a21) * hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _
    refine ⟨hdet F, ?_, ?_, ?_⟩
    · intro A₁ A₂ B₁ B₂ X
      refine ext4 _ _ ?_ ?_ ?_ ?_ <;> simp only [phiAction, sl2Mul, matMul, matTrans] <;> ring
    · intro X
      refine ext4 _ _ ?_ ?_ ?_ ?_ <;> simp only [phiAction, sl2One, matOne, matMul, matTrans] <;>
        ring
    · intro A B
      constructor
      · intro h
        have hA := A.det_eq_one
        simp only [det2] at hA
        have q1 : A.mat.a11 * B.mat.a11 = 1 := by
          have e := congrArg Mat2.a11 (h ⟨1, 0, 0, 0⟩)
          simp only [phiAction, matMul, matTrans] at e
          linear_combination e
        have q2 : A.mat.a21 * B.mat.a11 = 0 := by
          have e := congrArg Mat2.a21 (h ⟨1, 0, 0, 0⟩)
          simp only [phiAction, matMul, matTrans] at e
          linear_combination e
        have q3 : A.mat.a12 * B.mat.a11 = 0 := by
          have e := congrArg Mat2.a11 (h ⟨0, 0, 1, 0⟩)
          simp only [phiAction, matMul, matTrans] at e
          linear_combination e
        have q4 : A.mat.a11 * B.mat.a21 = 0 := by
          have e := congrArg Mat2.a12 (h ⟨1, 0, 0, 0⟩)
          simp only [phiAction, matMul, matTrans] at e
          linear_combination e
        have q5 : A.mat.a11 * B.mat.a12 = 0 := by
          have e := congrArg Mat2.a11 (h ⟨0, 1, 0, 0⟩)
          simp only [phiAction, matMul, matTrans] at e
          linear_combination e
        have q6 : A.mat.a11 * B.mat.a22 = 1 := by
          have e := congrArg Mat2.a12 (h ⟨0, 1, 0, 0⟩)
          simp only [phiAction, matMul, matTrans] at e
          linear_combination e
        have q7 : A.mat.a22 * B.mat.a11 = 1 := by
          have e := congrArg Mat2.a21 (h ⟨0, 0, 1, 0⟩)
          simp only [phiAction, matMul, matTrans] at e
          linear_combination e
        have ha11 : A.mat.a11 ≠ 0 := left_ne_zero_of_mul_eq_one q1
        have hb11 : B.mat.a11 ≠ 0 := right_ne_zero_of_mul_eq_one q1
        have h21 : A.mat.a21 = 0 := (mul_eq_zero.mp q2).resolve_right hb11
        have h12 : A.mat.a12 = 0 := (mul_eq_zero.mp q3).resolve_right hb11
        have k21 : B.mat.a21 = 0 := (mul_eq_zero.mp q4).resolve_left ha11
        have k12 : B.mat.a12 = 0 := (mul_eq_zero.mp q5).resolve_left ha11
        have dA : A.mat.a11 * A.mat.a22 = 1 := by linear_combination hA + A.mat.a12 * h21
        have k11 : B.mat.a11 = A.mat.a22 :=
          mul_left_cancel₀ ha11 (by linear_combination q1 - dA)
        have k22 : B.mat.a22 = A.mat.a22 :=
          mul_left_cancel₀ ha11 (by linear_combination q6 - dA)
        have sq : A.mat.a22 * A.mat.a22 = 1 := by linear_combination q7 - A.mat.a22 * k11
        have ha22 : A.mat.a22 ≠ 0 := left_ne_zero_of_mul_eq_one sq
        have h11 : A.mat.a11 = A.mat.a22 :=
          mul_right_cancel₀ ha22 (by linear_combination dA - sq)
        rcases mul_self_eq_one_iff.mp sq with hs | hs
        · left
          refine ⟨sext _ _ (ext4 _ _ ?_ ?_ ?_ ?_), sext _ _ (ext4 _ _ ?_ ?_ ?_ ?_)⟩
          · show A.mat.a11 = 1
            rw [h11, hs]
          · exact h12
          · exact h21
          · exact hs
          · show B.mat.a11 = 1
            rw [k11, hs]
          · exact k12
          · exact k21
          · show B.mat.a22 = 1
            rw [k22, hs]
        · right
          refine ⟨sext _ _ (ext4 _ _ ?_ ?_ ?_ ?_), sext _ _ (ext4 _ _ ?_ ?_ ?_ ?_)⟩
          · show A.mat.a11 = -1
            rw [h11, hs]
          · show A.mat.a12 = -0
            rw [h12, neg_zero]
          · show A.mat.a21 = -0
            rw [h21, neg_zero]
          · exact hs
          · show B.mat.a11 = -1
            rw [k11, hs]
          · show B.mat.a12 = -0
            rw [k12, neg_zero]
          · show B.mat.a21 = -0
            rw [k21, neg_zero]
          · show B.mat.a22 = -1
            rw [k22, hs]
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · intro X
          refine ext4 _ _ ?_ ?_ ?_ ?_ <;>
            simp only [phiAction, sl2One, matOne, matMul, matTrans] <;> ring
        · intro X
          refine ext4 _ _ ?_ ?_ ?_ ?_ <;>
            simp only [phiAction, sl2NegOne, matNeg, matOne, matMul, matTrans] <;> ring
  · intro F _
    refine ⟨?_, fun _ => rfl, ?_, ?_⟩
    · intro X
      simp only [det2, matTrans]
      ring
    · intro A B X
      refine ext4 _ _ ?_ ?_ ?_ ?_ <;> simp only [phiAction, matMul, matTrans] <;> ring
    · intro A B X
      rw [hdet]
  · intro F _
    refine ⟨?_, ?_, ?_, fun _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A B
      constructor
      · rintro ⟨c, hc, h⟩
        have q1 : A.mat.a11 * B.mat.a11 = c := by
          have e := congrArg Mat2.a11 h
          simp only [phiAction, matMul, matTrans, matE11, matSmul] at e
          linear_combination e
        have q2 : A.mat.a11 * B.mat.a21 = 0 := by
          have e := congrArg Mat2.a12 h
          simp only [phiAction, matMul, matTrans, matE11, matSmul] at e
          linear_combination e
        have q3 : A.mat.a21 * B.mat.a11 = 0 := by
          have e := congrArg Mat2.a21 h
          simp only [phiAction, matMul, matTrans, matE11, matSmul] at e
          linear_combination e
        have ha11 : A.mat.a11 ≠ 0 := fun h0 => hc (by rw [← q1, h0, zero_mul])
        have hb11 : B.mat.a11 ≠ 0 := fun h0 => hc (by rw [← q1, h0, mul_zero])
        exact ⟨(mul_eq_zero.mp q3).resolve_right hb11, (mul_eq_zero.mp q2).resolve_left ha11⟩
      · rintro ⟨hA, hB⟩
        have hA' : A.mat.a21 = 0 := hA
        have hB' : B.mat.a21 = 0 := hB
        have dA := A.det_eq_one
        have dB := B.det_eq_one
        simp only [det2] at dA dB
        have ha : A.mat.a11 ≠ 0 :=
          left_ne_zero_of_mul_eq_one (b := A.mat.a22) (by linear_combination dA + A.mat.a12 * hA')
        have hb : B.mat.a11 ≠ 0 :=
          left_ne_zero_of_mul_eq_one (b := B.mat.a22) (by linear_combination dB + B.mat.a12 * hB')
        refine ⟨A.mat.a11 * B.mat.a11, mul_ne_zero ha hb, ext4 _ _ ?_ ?_ ?_ ?_⟩
        · simp only [phiAction, matMul, matTrans, matE11, matSmul]
          ring
        · simp only [phiAction, matMul, matTrans, matE11, matSmul]
          linear_combination A.mat.a11 * hB'
        · simp only [phiAction, matMul, matTrans, matE11, matSmul]
          linear_combination B.mat.a11 * hA'
        · simp only [phiAction, matMul, matTrans, matE11, matSmul]
          linear_combination B.mat.a21 * hA'
    · rintro X ⟨h1, h2⟩
      show X.a11 * X.a22 - X.a12 * X.a21 = 0
      linear_combination X.a11 * h2 - X.a12 * h1
    · rintro X ⟨h1, h2⟩
      show X.a11 * X.a22 - X.a12 * X.a21 = 0
      linear_combination X.a11 * h2 - X.a21 * h1
    · intro A B
      constructor
      · intro h
        have dB := B.det_eq_one
        simp only [det2] at dB
        have e := (h ⟨B.mat.a22, -B.mat.a21, 0, 0⟩ ⟨rfl, rfl⟩).1
        simp only [phiAction, matMul, matTrans] at e
        show A.mat.a21 = 0
        linear_combination e - A.mat.a21 * dB
      · intro hA X hX
        have hA' : A.mat.a21 = 0 := hA
        obtain ⟨h1, h2⟩ := hX
        refine ⟨?_, ?_⟩
        · simp only [phiAction, matMul, matTrans]
          linear_combination (A.mat.a22 * B.mat.a11) * h1 + (A.mat.a22 * B.mat.a12) * h2 +
            (X.a11 * B.mat.a11 + X.a12 * B.mat.a12) * hA'
        · simp only [phiAction, matMul, matTrans]
          linear_combination (A.mat.a22 * B.mat.a21) * h1 + (A.mat.a22 * B.mat.a22) * h2 +
            (X.a11 * B.mat.a21 + X.a12 * B.mat.a22) * hA'
    · intro A B
      constructor
      · intro h
        have dA := A.det_eq_one
        simp only [det2] at dA
        have e := (h ⟨A.mat.a22, 0, -A.mat.a21, 0⟩ ⟨rfl, rfl⟩).1
        simp only [phiAction, matMul, matTrans] at e
        show B.mat.a21 = 0
        linear_combination e - B.mat.a21 * dA
      · intro hB X hX
        have hB' : B.mat.a21 = 0 := hB
        obtain ⟨h1, h2⟩ := hX
        refine ⟨?_, ?_⟩
        · simp only [phiAction, matMul, matTrans]
          linear_combination (A.mat.a11 * X.a11 + A.mat.a12 * X.a21) * hB' +
            (A.mat.a11 * B.mat.a22) * h1 + (A.mat.a12 * B.mat.a22) * h2
        · simp only [phiAction, matMul, matTrans]
          linear_combination (A.mat.a21 * X.a11 + A.mat.a22 * X.a21) * hB' +
            (A.mat.a21 * B.mat.a22) * h1 + (A.mat.a22 * B.mat.a22) * h2
    · intro A B
      constructor
      · rintro ⟨c, hc, h⟩
        have hdI := hdet F A B (matOne F)
        rw [h] at hdI
        simp only [det2, matSmul, matOne] at hdI
        have sq : c * c = 1 := by linear_combination hdI
        have e11 := congrArg Mat2.a11 h
        have e12 := congrArg Mat2.a12 h
        have e21 := congrArg Mat2.a21 h
        have e22 := congrArg Mat2.a22 h
        simp only [phiAction, matMul, matTrans, matOne, matSmul] at e11 e12 e21 e22
        rcases mul_self_eq_one_iff.mp sq with rfl | rfl
        · left
          refine ext4 _ _ ?_ ?_ ?_ ?_ <;> simp only [matMul, matTrans, matOne]
          · linear_combination e11
          · linear_combination e12
          · linear_combination e21
          · linear_combination e22
        · right
          refine ext4 _ _ ?_ ?_ ?_ ?_ <;> simp only [matMul, matTrans, matNeg, matOne]
          · linear_combination e11
          · linear_combination e12
          · linear_combination e21
          · linear_combination e22
      · rintro (h | h)
        · have e11 := congrArg Mat2.a11 h
          have e12 := congrArg Mat2.a12 h
          have e21 := congrArg Mat2.a21 h
          have e22 := congrArg Mat2.a22 h
          simp only [matMul, matTrans, matOne] at e11 e12 e21 e22
          refine ⟨1, one_ne_zero, ext4 _ _ ?_ ?_ ?_ ?_⟩ <;>
            simp only [phiAction, matMul, matTrans, matOne, matSmul]
          · linear_combination e11
          · linear_combination e12
          · linear_combination e21
          · linear_combination e22
        · have e11 := congrArg Mat2.a11 h
          have e12 := congrArg Mat2.a12 h
          have e21 := congrArg Mat2.a21 h
          have e22 := congrArg Mat2.a22 h
          simp only [matMul, matTrans, matNeg, matOne] at e11 e12 e21 e22
          refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ext4 _ _ ?_ ?_ ?_ ?_⟩ <;>
            simp only [phiAction, matMul, matTrans, matOne, matSmul]
          · linear_combination e11
          · linear_combination e12
          · linear_combination e21
          · linear_combination e22
    · rintro X₁ X₂ ⟨h1, h2⟩ ⟨h3, h4⟩
      simp only [det2, matAdd]
      linear_combination X₁.a11 * h4 + X₁.a22 * h3 - X₂.a21 * h1 - X₂.a12 * h2
    · intro A B X hAB
      obtain ⟨⟨a1, a2, a3, a4⟩, _⟩ := A
      obtain ⟨⟨b1, b2, b3, b4⟩, _⟩ := B
      obtain ⟨x1, x2, x3, x4⟩ := X
      simp only [IsDiag, IsAntiDiag] at hAB
      refine ⟨fun hX => ?_, fun hX => ?_⟩
      · simp only [IsDiag] at hX
        obtain ⟨rfl, rfl⟩ := hX
        rcases hAB with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;> refine ⟨?_, ?_⟩ <;>
          simp only [phiAction, matMul, matTrans] <;> ring
      · simp only [IsAntiDiag] at hX
        obtain ⟨rfl, rfl⟩ := hX
        rcases hAB with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;> refine ⟨?_, ?_⟩ <;>
          simp only [phiAction, matMul, matTrans] <;> ring
    · intro A B X hAB
      obtain ⟨⟨a1, a2, a3, a4⟩, _⟩ := A
      obtain ⟨⟨b1, b2, b3, b4⟩, _⟩ := B
      obtain ⟨x1, x2, x3, x4⟩ := X
      simp only [IsDiag, IsAntiDiag] at hAB
      refine ⟨fun hX => ?_, fun hX => ?_⟩
      · simp only [IsDiag] at hX
        obtain ⟨rfl, rfl⟩ := hX
        rcases hAB with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;> refine ⟨?_, ?_⟩ <;>
          simp only [phiAction, matMul, matTrans] <;> ring
      · simp only [IsAntiDiag] at hX
        obtain ⟨rfl, rfl⟩ := hX
        rcases hAB with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;> refine ⟨?_, ?_⟩ <;>
          simp only [phiAction, matMul, matTrans] <;> ring
  · intro G₁ G₂ H
    have hi₁ : G₁.inv G₁.one = G₁.one := by
      have := G₁.mul_inv G₁.one
      rwa [G₁.one_mul] at this
    have hi₂ : G₂.inv G₂.one = G₂.one := by
      have := G₂.mul_inv G₂.one
      rwa [G₂.one_mul] at this
    refine ⟨⟨H.one_mem, ?_, ?_, ?_⟩, ⟨H.one_mem, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro a b ha hb
      have := H.mul_mem ha hb
      rwa [G₂.one_mul] at this
    · intro a ha
      have := H.inv_mem ha
      rwa [hi₂] at this
    · intro g n hn
      obtain ⟨g₂, hg⟩ := H.surj_left g
      have := H.mul_mem (H.mul_mem hg hn) (H.inv_mem hg)
      rwa [G₂.mul_one, G₂.mul_inv] at this
    · intro a b ha hb
      have := H.mul_mem ha hb
      rwa [G₁.one_mul] at this
    · intro a ha
      have := H.inv_mem ha
      rwa [hi₁] at this
    · intro g n hn
      obtain ⟨g₁, hg⟩ := H.surj_right g
      have := H.mul_mem (H.mul_mem hg hn) (H.inv_mem hg)
      rwa [G₁.mul_one, G₁.mul_inv] at this
    · intro g₁ g₁' g₂ g₂' h h'
      have hq := H.mul_mem (H.inv_mem h) h'
      constructor
      · intro hN
        have := H.mul_mem (H.inv_mem hN) hq
        rwa [G₁.inv_mul, hi₂, G₂.one_mul] at this
      · intro hN
        have := H.mul_mem hq (H.inv_mem hN)
        rwa [hi₁, G₁.mul_one, G₂.mul_inv] at this
    · intro g₁ h₁ g₂ h₂ h a b
      have := H.mul_mem (H.mul_mem h a) b
      rwa [G₁.mul_one, ← G₁.mul_assoc, G₁.mul_inv, G₁.one_mul, G₂.mul_one, ← G₂.mul_assoc,
        G₂.mul_inv, G₂.one_mul] at this

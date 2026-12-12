import OMAStatements.S_mo_513914

open OMA.S_mo_513914

namespace OMA.P_mo_513914

theorem matExt {F : Type} {X Y : Mat2 F}
    (h₁ : X.a11 = Y.a11) (h₂ : X.a12 = Y.a12)
    (h₃ : X.a21 = Y.a21) (h₄ : X.a22 = Y.a22) : X = Y := by
  cases X
  cases Y
  simp_all

theorem slExt {F : Type} [Field F] {A B : SL2 F} (h : A.mat = B.mat) : A = B := by
  cases A
  cases B
  cases h
  rfl

theorem detAction {F : Type} [Field F] (A B : SL2 F) (X : Mat2 F) :
    det2 (phiAction A B X) = det2 X := by
  calc
    _ = det2 A.mat * det2 B.mat * det2 X := by simp only [det2, phiAction, matMul, matTrans]; ring
    _ = _ := by rw [A.det_eq_one, B.det_eq_one, one_mul, one_mul]

theorem phiOne {F : Type} [Field F] (A B : SL2 F) :
    phiAction A B (matOne F) = matMul A.mat (matTrans B.mat) := by
  apply matExt <;> simp [phiAction, matMul, matOne]

theorem signs {F : Type} [Field F] {c : F} (h : c * c = 1) : c = 1 ∨ c = -1 := by
  have hz : (c - 1) * (c + 1) = 0 := by
    calc
      _ = c * c - 1 := by ring
      _ = 0 := by rw [h, sub_self]
  rcases mul_eq_zero.mp hz with hz | hz
  · exact Or.inl (sub_eq_zero.mp hz)
  · exact Or.inr (eq_neg_of_add_eq_zero_left hz)

theorem kernel {F : Type} [Field F] (A B : SL2 F)
    (h : ∀ X, phiAction A B X = X) :
    (A = sl2One F ∧ B = sl2One F) ∨ (A = sl2NegOne F ∧ B = sl2NegOne F) := by
  have h11 := h (matE11 F)
  have h22 := h ⟨0, 0, 0, 1⟩
  have h12 := h ⟨0, 1, 0, 0⟩
  have h21 := h ⟨0, 0, 1, 0⟩
  have p : A.mat.a11 * B.mat.a11 = 1 := by simpa [phiAction, matMul, matTrans, matE11] using congrArg Mat2.a11 h11
  have q : A.mat.a22 * B.mat.a22 = 1 := by simpa [phiAction, matMul, matTrans] using congrArg Mat2.a22 h22
  have r : A.mat.a11 * B.mat.a22 = 1 := by simpa [phiAction, matMul, matTrans] using congrArg Mat2.a12 h12
  have s : A.mat.a22 * B.mat.a11 = 1 := by simpa [phiAction, matMul, matTrans] using congrArg Mat2.a21 h21
  have ha : A.mat.a11 ≠ 0 := by intro z; simp [z] at p
  have hb : B.mat.a11 ≠ 0 := by intro z; simp [z] at p
  have ha' : A.mat.a22 ≠ 0 := by intro z; simp [z] at q
  have hb' : B.mat.a22 ≠ 0 := by intro z; simp [z] at q
  have a21 : A.mat.a21 = 0 := (mul_eq_zero.mp (by simpa [phiAction, matMul, matTrans, matE11] using congrArg Mat2.a21 h11)).resolve_right hb
  have b21 : B.mat.a21 = 0 := (mul_eq_zero.mp (by simpa [phiAction, matMul, matTrans, matE11] using congrArg Mat2.a12 h11)).resolve_left ha
  have a12 : A.mat.a12 = 0 := (mul_eq_zero.mp (by simpa [phiAction, matMul, matTrans] using congrArg Mat2.a12 h22)).resolve_right hb'
  have b12 : B.mat.a12 = 0 := (mul_eq_zero.mp (by simpa [phiAction, matMul, matTrans] using congrArg Mat2.a21 h22)).resolve_left ha'
  have da := mul_right_cancel₀ hb (s.trans p.symm)
  have db := mul_left_cancel₀ ha (r.trans p.symm)
  have sq : A.mat.a11 * A.mat.a11 = 1 := by simpa [det2, a12, da] using A.det_eq_one
  have same := mul_left_cancel₀ ha (p.trans sq.symm)
  rcases signs sq with hc | hc
  · left
    constructor <;> apply slExt <;> apply matExt <;> simp [sl2One, matOne, a12, a21, b12, b21, da, db, same, hc]
  · right
    constructor <;> apply slExt <;> apply matExt <;> simp [sl2NegOne, matNeg, matOne, a12, a21, b12, b21, da, db, same, hc]

theorem colZero {F : Type} [Field F] (A : SL2 F) {a : F}
    (h₁ : a * A.mat.a11 = 0) (h₂ : a * A.mat.a21 = 0) : a = 0 := by
  by_contra ha
  have h := A.det_eq_one
  simp [det2, (mul_eq_zero.mp h₁).resolve_left ha, (mul_eq_zero.mp h₂).resolve_left ha] at h

theorem ruling {F : Type} [Field F] (A B : SL2 F) :
    (∀ X, InWL X → InWL (phiAction A B X)) ↔ IsUpperTri A.mat := by
  constructor
  · intro h
    have e := h (matE11 F) (by simp [InWL, matE11])
    exact colZero B (by simpa [InWL, phiAction, matMul, matTrans, matE11] using e.1)
      (by simpa [InWL, phiAction, matMul, matTrans, matE11] using e.2)
  · rintro ha X ⟨hx, hy⟩
    simp [InWL, phiAction, matMul, matTrans, show A.mat.a21 = 0 from ha, hx, hy]

theorem swap {F : Type} [Field F] (A B : SL2 F) (X : Mat2 F) :
    matTrans (phiAction A B (matTrans X)) = phiAction B A X := by
  apply matExt <;> simp only [phiAction, matMul, matTrans] <;> ring

theorem groups (G K : Grp) (H : SubdirectProd G K) :
    IsNormalSubgrp G (fun g => H.mem g K.one) ∧
    IsNormalSubgrp K (fun k => H.mem G.one k) ∧
    (∀ {g g'} {k k'}, H.mem g k → H.mem g' k' →
      (H.mem (G.mul (G.inv g) g') K.one ↔ H.mem G.one (K.mul (K.inv k) k'))) ∧
    (∀ {g a} {k b}, H.mem g k → H.mem (G.mul (G.inv g) a) K.one →
      H.mem G.one (K.mul (K.inv k) b) → H.mem a b) := by
  have invOne (J : Grp) : J.inv J.one = J.one := by simpa only [J.mul_one] using J.inv_mul J.one
  refine ⟨⟨H.one_mem, ?_, ?_, ?_⟩, ⟨H.one_mem, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b ha hb; simpa only [K.mul_one] using H.mul_mem ha hb
  · intro a ha; simpa only [invOne] using H.inv_mem ha
  · intro g n hn
    obtain ⟨k, hk⟩ := H.surj_left g
    simpa only [K.mul_one, K.mul_inv] using H.mul_mem (H.mul_mem hk hn) (H.inv_mem hk)
  · intro a b ha hb; simpa only [G.mul_one] using H.mul_mem ha hb
  · intro a ha; simpa only [invOne] using H.inv_mem ha
  · intro k n hn
    obtain ⟨g, hg⟩ := H.surj_right k
    simpa only [G.mul_one, G.mul_inv] using H.mul_mem (H.mul_mem hg hn) (H.inv_mem hg)
  · intro g g' k k' hg hg'
    have d := H.mul_mem (H.inv_mem hg) hg'
    constructor <;> intro h
    · simpa only [G.inv_mul, K.mul_one, invOne, K.one_mul] using H.mul_mem (H.inv_mem h) d
    · simpa only [K.inv_mul, G.one_mul, invOne] using H.mul_mem (H.inv_mem h) d
  · intro g a k b hg ha hb
    simpa only [← G.mul_assoc, ← K.mul_assoc, G.mul_inv, K.mul_inv, G.one_mul, K.one_mul, G.mul_one, K.mul_one]
      using H.mul_mem (H.mul_mem hg ha) hb

end OMA.P_mo_513914

open OMA.P_mo_513914

theorem OMA.solution : type_of% @OMA.S_mo_513914.main := by
  refine ⟨?_, ?_, ?_, groups⟩
  · intro F _
    refine ⟨detAction, ?_, ?_, ?_⟩
    · intros; apply matExt <;> simp only [phiAction, matMul, matTrans, sl2Mul] <;> ring
    · intro X; apply matExt <;> simp [phiAction, sl2One, matOne, matMul, matTrans]
    · intro A B
      refine ⟨kernel A B, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) X <;>
        apply matExt <;> simp [phiAction, sl2One, sl2NegOne, matNeg, matOne, matMul, matTrans]
  · intro F _
    exact ⟨fun X => by simp only [det2, matTrans]; ring, fun X => by cases X; rfl,
      swap, fun A B X => by rw [detAction]⟩
  · intro F _
    refine ⟨?_, ?_, ?_, ?_, ruling, ?_, ?_, ?_, ?_, ?_⟩
    · intro A B
      constructor
      · rintro ⟨c, hc, h⟩
        have h11 : A.mat.a11 * B.mat.a11 = c := by simpa [phiAction, matMul, matTrans, matE11, matSmul] using congrArg Mat2.a11 h
        have hn : A.mat.a11 * B.mat.a11 ≠ 0 := by rwa [h11]
        have h21 : A.mat.a21 * B.mat.a11 = 0 := by simpa [phiAction, matMul, matTrans, matE11, matSmul] using congrArg Mat2.a21 h
        have h12 : A.mat.a11 * B.mat.a21 = 0 := by simpa [phiAction, matMul, matTrans, matE11, matSmul] using congrArg Mat2.a12 h
        exact ⟨(mul_eq_zero.mp h21).resolve_right (right_ne_zero_of_mul hn), (mul_eq_zero.mp h12).resolve_left (left_ne_zero_of_mul hn)⟩
      · rintro ⟨ha, hb⟩
        change A.mat.a21 = 0 at ha
        change B.mat.a21 = 0 at hb
        have da : A.mat.a11 * A.mat.a22 = 1 := by simpa [det2, ha] using A.det_eq_one
        have db : B.mat.a11 * B.mat.a22 = 1 := by simpa [det2, hb] using B.det_eq_one
        refine ⟨_, mul_ne_zero (left_ne_zero_of_mul_eq_one da) (left_ne_zero_of_mul_eq_one db), ?_⟩
        apply matExt <;> simp [phiAction, matMul, matTrans, matE11, matSmul, ha, hb]
    · rintro X ⟨h, k⟩; simp [det2, h, k]
    · rintro X ⟨h, k⟩; simp [det2, h, k]
    · intro X; rfl
    · intro A B
      have ts (X : Mat2 F) : matTrans (matTrans X) = X := by cases X; rfl
      have ht (X : Mat2 F) : InWR X ↔ InWL (matTrans X) := Iff.rfl
      rw [← ruling B A]
      constructor <;> intro h X hx
      · rw [← swap]; exact (ht _).mp (h _ ((ht _).mpr (by rwa [ts])))
      · apply (ht _).mpr
        have hs := swap A B (matTrans X)
        rw [ts] at hs
        rw [hs]
        exact h _ ((ht _).mp hx)
    · intro A B
      constructor
      · rintro ⟨c, _, h⟩
        have hd := detAction A B (matOne F)
        rw [h] at hd
        have sq : c * c = 1 := by simpa [det2, matSmul, matOne] using hd
        rcases signs sq with rfl | rfl
        · left; rw [phiOne] at h; simpa [matSmul, matOne] using h
        · right; rw [phiOne] at h; simpa [matSmul, matNeg, matOne] using h
      · rintro (h | h)
        · refine ⟨1, one_ne_zero, ?_⟩; rw [phiOne, h]; simp [matSmul, matOne]
        · refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_⟩; rw [phiOne, h]; simp [matSmul, matNeg, matOne]
    · rintro X Y ⟨a, b⟩ ⟨c, d⟩; simp [det2, matAdd, a, b, c, d] <;> ring
    · rintro A B X (⟨⟨a,b⟩,⟨c,d⟩⟩ | ⟨⟨a,b⟩,⟨c,d⟩⟩) <;>
        constructor <;> rintro ⟨e,f⟩ <;> simp [IsDiag, IsAntiDiag, phiAction, matMul, matTrans, a,b,c,d,e,f]
    · rintro A B X (⟨⟨a,b⟩,⟨c,d⟩⟩ | ⟨⟨a,b⟩,⟨c,d⟩⟩) <;>
        constructor <;> rintro ⟨e,f⟩ <;> simp [IsDiag, IsAntiDiag, phiAction, matMul, matTrans, a,b,c,d,e,f]

import OMAStatements.S_mo_513914
import Mathlib

namespace OMA.P_mo_513914
open OMA.S_mo_513914

variable {F : Type} [Field F]

theorem sl2_ext {A B : SL2 F} (h : A.mat = B.mat) : A = B := by
  cases A; cases B; cases h; rfl

theorem det_phi (A B : SL2 F) (X : Mat2 F) : det2 (phiAction A B X) = det2 X := by
  obtain ⟨⟨a, b, c, d⟩, hA⟩ := A
  obtain ⟨⟨e, f, g, h⟩, hB⟩ := B
  obtain ⟨x, y, z, w⟩ := X
  have hA' : a * d - b * c = 1 := hA
  have hB' : e * h - f * g = 1 := hB
  simp only [det2, phiAction, matMul, matTrans]
  linear_combination ((x * w - y * z) * (e * h - f * g)) * hA' + (x * w - y * z) * hB'

theorem p1 : (∀ (A B : SL2 F) (X : Mat2 F), det2 (phiAction A B X) = det2 X) ∧
      (∀ (A₁ A₂ B₁ B₂ : SL2 F) (X : Mat2 F),
        phiAction (sl2Mul A₁ A₂) (sl2Mul B₁ B₂) X = phiAction A₁ B₁ (phiAction A₂ B₂ X)) ∧
      (∀ (X : Mat2 F), phiAction (sl2One F) (sl2One F) X = X) ∧
      (∀ (A B : SL2 F),
        (∀ X : Mat2 F, phiAction A B X = X) ↔
        ((A = sl2One F ∧ B = sl2One F) ∨ (A = sl2NegOne F ∧ B = sl2NegOne F))) := by
  refine ⟨det_phi, ?_, ?_, ?_⟩
  · intro A₁ A₂ B₁ B₂ X
    simp only [phiAction, sl2Mul, matMul, matTrans, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro X
    simp only [phiAction, sl2One, matOne, matMul, matTrans]
    cases X; simp
  · intro A B
    constructor
    swap
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) X <;> cases X <;>
        simp [phiAction, sl2One, sl2NegOne, matNeg, matOne, matMul, matTrans]
    · obtain ⟨⟨a, b, c, d⟩, hA⟩ := A
      obtain ⟨⟨e, f, g, h⟩, hB⟩ := B
      simp only [det2] at hA hB
      intro H
      have h11 := H ⟨1, 0, 0, 0⟩
      have h12 := H ⟨0, 1, 0, 0⟩
      have h21 := H ⟨0, 0, 1, 0⟩
      have h22 := H ⟨0, 0, 0, 1⟩
      simp only [phiAction, matMul, matTrans, Mat2.mk.injEq] at h11 h12 h21 h22
      obtain ⟨e1, e2, e3, e4⟩ := h11
      obtain ⟨f1, f2, f3, f4⟩ := h12
      obtain ⟨g1, g2, g3, g4⟩ := h21
      obtain ⟨k1, k2, k3, k4⟩ := h22
      have hae : a * e = 1 := by linear_combination e1
      have hg : g = 0 := by linear_combination (-g) * hae + e * e2
      have hc : c = 0 := by linear_combination (-c) * hae + a * e3
      have hf : f = 0 := by linear_combination (-f) * hae + e * f1
      have hah : a * h = 1 := by linear_combination f2
      have hb : b = 0 := by linear_combination (-b) * hah + a * k2
      have hde : d * e = 1 := by linear_combination g3
      have hda : d = a := by linear_combination (-d) * hae + a * hde
      have heh : e = h := by linear_combination (-e) * hah + h * hae
      subst hg hc hf hb
      subst d
      subst h
      have ha2 : a * a = 1 := by linear_combination hA
      have hea : e = a := by linear_combination (-e) * ha2 + a * hae
      subst hea
      rcases mul_self_eq_one_iff.mp ha2 with h1 | h1
      · subst h1; left; exact ⟨sl2_ext (by simp [sl2One, matOne]), sl2_ext (by simp [sl2One, matOne])⟩
      · subst h1; right
        exact ⟨sl2_ext (by simp [sl2NegOne, matNeg, matOne]),
          sl2_ext (by simp [sl2NegOne, matNeg, matOne])⟩

theorem p2 : (∀ (X : Mat2 F), det2 (matTrans X) = det2 X) ∧
      (∀ (X : Mat2 F), matTrans (matTrans X) = X) ∧
      (∀ (A B : SL2 F) (X : Mat2 F),
        matTrans (phiAction A B (matTrans X)) = phiAction B A X) ∧
      (∀ (A B : SL2 F) (X : Mat2 F),
        det2 (phiAction A B X) = 0 ↔ det2 X = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X; simp only [det2, matTrans]; ring
  · intro X; rfl
  · intro A B X
    simp only [phiAction, matMul, matTrans, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro A B X; rw [det_phi]

theorem p3 : (∀ (A B : SL2 F),
        (∃ c : F, c ≠ 0 ∧ phiAction A B (matE11 F) = matSmul c (matE11 F)) ↔
        (IsUpperTri A.mat ∧ IsUpperTri B.mat)) ∧
      (∀ X : Mat2 F, InWL X → det2 X = 0) ∧
      (∀ X : Mat2 F, InWR X → det2 X = 0) ∧
      (∀ X : Mat2 F, InWR X ↔ InWL (matTrans X)) ∧
      (∀ (A B : SL2 F),
        (∀ X : Mat2 F, InWL X → InWL (phiAction A B X)) ↔ IsUpperTri A.mat) ∧
      (∀ (A B : SL2 F),
        (∀ X : Mat2 F, InWR X → InWR (phiAction A B X)) ↔ IsUpperTri B.mat) ∧
      (∀ (A B : SL2 F),
        (∃ c : F, c ≠ 0 ∧ phiAction A B (matOne F) = matSmul c (matOne F)) ↔
        (matMul A.mat (matTrans B.mat) = matOne F ∨
         matMul A.mat (matTrans B.mat) = matNeg (matOne F))) ∧
      (∀ (X₁ X₂ : Mat2 F),
        IsDiag X₁ → IsAntiDiag X₂ → det2 (matAdd X₁ X₂) = det2 X₁ + det2 X₂) ∧
      (∀ (A B : SL2 F) (X : Mat2 F),
        ((IsDiag A.mat ∧ IsDiag B.mat) ∨ (IsAntiDiag A.mat ∧ IsAntiDiag B.mat)) →
        (IsDiag X → IsDiag (phiAction A B X)) ∧
        (IsAntiDiag X → IsAntiDiag (phiAction A B X))) ∧
      (∀ (A B : SL2 F) (X : Mat2 F),
        ((IsDiag A.mat ∧ IsAntiDiag B.mat) ∨ (IsAntiDiag A.mat ∧ IsDiag B.mat)) →
        (IsDiag X → IsAntiDiag (phiAction A B X)) ∧
        (IsAntiDiag X → IsDiag (phiAction A B X))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨a, b, c, d⟩, hA⟩ ⟨⟨e, f, g, h⟩, hB⟩
    simp only [det2] at hA hB
    simp only [phiAction, matMul, matTrans, matE11, matSmul, Mat2.mk.injEq, IsUpperTri]
    constructor
    · rintro ⟨k, hk, e1, e2, e3, e4⟩
      simp only [mul_one, mul_zero, add_zero, zero_mul] at e1 e2 e3 e4
      have ha : a ≠ 0 := by rintro rfl; apply hk; rw [← e1]; ring
      have he : e ≠ 0 := by rintro rfl; apply hk; rw [← e1]; ring
      exact ⟨by simpa [he] using e3, by simpa [ha] using e2⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨a * e, ?_, ?_⟩
      · have : a * d = 1 := by linear_combination hA
        have : e * h = 1 := by linear_combination hB
        apply mul_ne_zero <;> rintro rfl <;> simp_all
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · rintro ⟨x, y, z, w⟩ ⟨h1, h2⟩; simp only at h1 h2; simp [det2, h1, h2]
  · rintro ⟨x, y, z, w⟩ ⟨h1, h2⟩; simp only at h1 h2; simp [det2, h1, h2]
  · intro X; rfl
  · rintro ⟨⟨a, b, c, d⟩, hA⟩ ⟨⟨e, f, g, h⟩, hB⟩
    simp only [det2] at hA hB
    simp only [InWL, IsUpperTri, phiAction, matMul, matTrans]
    constructor
    · intro H
      obtain ⟨e1, e2⟩ := H ⟨1, 0, 0, 0⟩ ⟨rfl, rfl⟩
      simp only [mul_one, mul_zero, add_zero, zero_mul] at e1 e2
      linear_combination (-c) * hB + h * e1 - f * e2
    · rintro rfl ⟨x, y, z, w⟩ ⟨h1, h2⟩
      simp only at h1 h2; subst h1 h2; simp
  · rintro ⟨⟨a, b, c, d⟩, hA⟩ ⟨⟨e, f, g, h⟩, hB⟩
    simp only [det2] at hA hB
    simp only [InWR, IsUpperTri, phiAction, matMul, matTrans]
    constructor
    · intro H
      obtain ⟨e1, e2⟩ := H ⟨1, 0, 0, 0⟩ ⟨rfl, rfl⟩
      simp only [mul_one, mul_zero, add_zero, zero_mul] at e1 e2
      linear_combination (-g) * hA + d * e1 - b * e2
    · rintro rfl ⟨x, y, z, w⟩ ⟨h1, h2⟩
      simp only at h1 h2; subst h1 h2; simp
  · rintro ⟨⟨a, b, c, d⟩, hA⟩ ⟨⟨e, f, g, h⟩, hB⟩
    simp only [det2] at hA hB
    simp only [phiAction, matMul, matTrans, matOne, matSmul, matNeg, Mat2.mk.injEq]
    simp only [mul_one, mul_zero, add_zero, zero_add]
    constructor
    · rintro ⟨k, hk, e1, e2, e3, e4⟩
      have hk2 : k * k = 1 := by
        linear_combination (-k) * e1 - (a * e + b * f) * e4 + (c * e + d * f) * e2 +
          (e * h - f * g) * hA + hB
      rcases mul_self_eq_one_iff.mp hk2 with rfl | rfl
      · left; exact ⟨e1, e2, e3, e4⟩
      · right; exact ⟨e1, by simpa using e2, by simpa using e3, e4⟩
    · rintro (⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩)
      · exact ⟨1, one_ne_zero, by simp [e1, e2, e3, e4]⟩
      · exact ⟨-1, by simp, by simp [e1, e2, e3, e4]⟩
  · rintro ⟨x, y, z, w⟩ ⟨p, q, r, s⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; simp [det2, matAdd, sub_eq_add_neg]
  · rintro ⟨⟨a, b, c, d⟩, hA⟩ ⟨⟨e, f, g, h⟩, hB⟩ ⟨x, y, z, w⟩ H
    simp only [IsDiag, IsAntiDiag] at H ⊢
    rcases H with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ <;> subst h1 h2 h3 h4 <;>
      constructor <;> rintro ⟨h5, h6⟩ <;> subst h5 h6 <;>
      simp [phiAction, matMul, matTrans]
  · rintro ⟨⟨a, b, c, d⟩, hA⟩ ⟨⟨e, f, g, h⟩, hB⟩ ⟨x, y, z, w⟩ H
    simp only [IsDiag, IsAntiDiag] at H ⊢
    rcases H with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ <;> subst h1 h2 h3 h4 <;>
      constructor <;> rintro ⟨h5, h6⟩ <;> subst h5 h6 <;>
      simp [phiAction, matMul, matTrans]

theorem goursat (G₁ G₂ : Grp) (H : SubdirectProd G₁ G₂) :
      IsNormalSubgrp G₁ (fun g₁ => H.mem g₁ G₂.one) ∧
      IsNormalSubgrp G₂ (fun g₂ => H.mem G₁.one g₂) ∧
      (∀ {g₁ g₁' : G₁.carrier} {g₂ g₂' : G₂.carrier},
        H.mem g₁ g₂ → H.mem g₁' g₂' →
        (H.mem (G₁.mul (G₁.inv g₁) g₁') G₂.one ↔ H.mem G₁.one (G₂.mul (G₂.inv g₂) g₂'))) ∧
      (∀ {g₁ h₁ : G₁.carrier} {g₂ h₂ : G₂.carrier},
        H.mem g₁ g₂ →
        H.mem (G₁.mul (G₁.inv g₁) h₁) G₂.one →
        H.mem G₁.one (G₂.mul (G₂.inv g₂) h₂) →
        H.mem h₁ h₂) := by
  have i1 : G₁.inv G₁.one = G₁.one := by
    have := G₁.mul_inv G₁.one; rwa [G₁.one_mul] at this
  have i2 : G₂.inv G₂.one = G₂.one := by
    have := G₂.mul_inv G₂.one; rwa [G₂.one_mul] at this
  refine ⟨⟨H.one_mem, ?_, ?_, ?_⟩, ⟨H.one_mem, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b ha hb; have := H.mul_mem ha hb; rwa [G₂.one_mul] at this
  · intro a ha; have := H.inv_mem ha; rwa [i2] at this
  · intro g n hn
    obtain ⟨g₂, hg⟩ := H.surj_left g
    have := H.mul_mem (H.mul_mem hg hn) (H.inv_mem hg)
    rwa [G₂.mul_one, G₂.mul_inv] at this
  · intro a b ha hb; have := H.mul_mem ha hb; rwa [G₁.one_mul] at this
  · intro a ha; have := H.inv_mem ha; rwa [i1] at this
  · intro g n hn
    obtain ⟨g₁, hg⟩ := H.surj_right g
    have := H.mul_mem (H.mul_mem hg hn) (H.inv_mem hg)
    rwa [G₁.mul_one, G₁.mul_inv] at this
  · intro g₁ g₁' g₂ g₂' h h'
    have P := H.mul_mem (H.inv_mem h) h'
    constructor
    · intro hk
      have := H.mul_mem (H.inv_mem hk) P
      rwa [G₁.inv_mul, i2, G₂.one_mul] at this
    · intro hm
      have := H.mul_mem P (H.inv_mem hm)
      rwa [G₂.mul_inv, i1, G₁.mul_one] at this
  · intro g₁ h₁ g₂ h₂ h hk hm
    have A := H.mul_mem h hk
    rw [← G₁.mul_assoc, G₁.mul_inv, G₁.one_mul, G₂.mul_one] at A
    have B := H.mul_mem A hm
    rwa [G₁.mul_one, ← G₂.mul_assoc, G₂.mul_inv, G₂.one_mul] at B

end OMA.P_mo_513914

open OMA.S_mo_513914 OMA.P_mo_513914 in
/-- Coordinate computations with explicit 2x2 matrices (kernel via test matrices E_ij) plus an elementary Goursat argument. -/
theorem OMA.solution : type_of% @OMA.S_mo_513914.main :=
  ⟨fun _ _ => p1, fun _ _ => p2, fun _ _ => p3, goursat⟩

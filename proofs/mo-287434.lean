import OMAStatements.S_mo_287434

/-!
# MathOverflow 287434: Real endomorphism algebra of abelian surface is never C? (Proof)

Source: https://mathoverflow.net/questions/287434
Title: Real endomorphism algebra of abelian surface is never C?
-/

namespace OMA.P_mo_287434

open OMA.S_mo_287434

/-! ### Part 1: Basic algebraic helpers -/

private theorem fieldEmbed_ne_zero {F R : Type} [Field F] [Field R]
    (ι : FieldEmbed F R) {x : F} (hx : x ≠ 0) : ι.toFun x ≠ 0 := by
  intro h0
  have h1 : ι.toFun (x * x⁻¹) = 1 := by
    rw [mul_inv_cancel₀ hx, ι.map_one]
  rw [ι.map_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

private theorem mulMat4_assoc {F : Type} [Field F] (A B C : Mat4 F) :
    mulMat4 (mulMat4 A B) C = mulMat4 A (mulMat4 B C) := by
  funext i j
  dsimp [mulMat4]
  ring

private theorem mapMat4_mul {F R : Type} [Field F] [Field R]
    (ι : FieldEmbed F R) (A B : Mat4 F) :
    mapMat4 ι (mulMat4 A B) = mulMat4 (mapMat4 ι A) (mapMat4 ι B) := by
  funext i j
  dsimp [mapMat4, mulMat4]
  rw [ι.map_add, ι.map_add, ι.map_add, ι.map_mul, ι.map_mul, ι.map_mul, ι.map_mul]

private theorem inRatEnd_mul {F R : Type} [Field F] [Field R]
    (ι : FieldEmbed F R) (J : Mat2C R) {A B : Mat4 F}
    (hA : InRatEnd ι J A) (hB : InRatEnd ι J B) :
    InRatEnd ι J (mulMat4 A B) := by
  dsimp [InRatEnd] at hA hB ⊢
  rw [mapMat4_mul, mulMat4_assoc, hB, ← mulMat4_assoc, hA, mulMat4_assoc]

/-! ### Part 2: Classification of H_{a,b}-polarized complex structures J on C(R)^2 -/

private theorem polarized_re_zero {R : Type} [Field R] {c x : R}
    (h2 : (2 : R) ≠ 0) (hc : c ≠ 0) (h : c * x = -c * x) : x = 0 := by
  have hprod : (2 * c) * x = 0 := by
    calc (2 * c) * x = c * x + c * x := by ring
      _ = -c * x + c * x := by rw [h]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero h2 hc)

private theorem classify_polarized_J (R : Type) [Field R] (a b : R) (J : Mat2C R)
    (h2 : (2 : R) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hP : IsPolarizedComplexStructure a b J) :
    J = Mat2C.posI ∨ J = Mat2C.negI ∨ Cpx.add J.a11 J.a22 = Cpx.zero := by
  rcases hP with ⟨hsq, h11re_eq, h22re_eq, h12re_eq, h12im_eq⟩
  have h11re : J.a11.re = 0 := polarized_re_zero h2 ha h11re_eq
  have h22re : J.a22.re = 0 := polarized_re_zero h2 hb h22re_eq
  by_cases hsum : J.a11.im + J.a22.im = 0
  · refine Or.inr (Or.inr ?_)
    cases J with
    | mk a11 a12 a21 a22 =>
      cases a11 with
      | mk r1 i1 =>
        cases a22 with
        | mk r2 i2 =>
          dsimp [Cpx.add, Cpx.zero] at h11re h22re hsum ⊢
          rw [h11re, h22re, zero_add, hsum]
  · have ha12_re : (Mat2C.mul J J).a12.re = 0 := by
      rw [hsq]; rfl
    have ha12_im : (Mat2C.mul J J).a12.im = 0 := by
      rw [hsq]; rfl
    dsimp [Mat2C.mul, Cpx.add, Cpx.mul] at ha12_re ha12_im
    rw [h11re, h22re] at ha12_re ha12_im
    have h12im_mul : -J.a12.im * (J.a11.im + J.a22.im) = 0 := by
      calc -J.a12.im * (J.a11.im + J.a22.im)
          = (0 * J.a12.re - J.a11.im * J.a12.im) + (J.a12.re * 0 - J.a12.im * J.a22.im) := by ring
        _ = 0 := ha12_re
    have h12re_mul : J.a12.re * (J.a11.im + J.a22.im) = 0 := by
      calc J.a12.re * (J.a11.im + J.a22.im)
          = (0 * J.a12.im + J.a11.im * J.a12.re) + (J.a12.re * J.a22.im + J.a12.im * 0) := by ring
        _ = 0 := ha12_im
    have h12im : J.a12.im = 0 := by
      have hneg : -J.a12.im = 0 := (mul_eq_zero.mp h12im_mul).resolve_right hsum
      calc J.a12.im = -(-J.a12.im) := by ring
        _ = -0 := by rw [hneg]
        _ = 0 := by ring
    have h12re : J.a12.re = 0 := (mul_eq_zero.mp h12re_mul).resolve_right hsum
    have h21re : J.a21.re = 0 := by
      rw [h12re, mul_zero] at h12re_eq
      have h0 : b * J.a21.re = 0 := by
        calc b * J.a21.re = -(-b * J.a21.re) := by ring
          _ = -0 := by rw [← h12re_eq]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h0).resolve_left hb
    have h21im : J.a21.im = 0 := by
      rw [h12im, mul_zero] at h12im_eq
      exact (mul_eq_zero.mp h12im_eq.symm).resolve_left hb
    have ha11_re : (Mat2C.mul J J).a11.re = -1 := by
      rw [hsq]; rfl
    have ha22_re : (Mat2C.mul J J).a22.re = -1 := by
      rw [hsq]; rfl
    dsimp [Mat2C.mul, Cpx.add, Cpx.mul] at ha11_re ha22_re
    rw [h11re, h12re, h12im, h21re, h21im] at ha11_re
    rw [h22re, h12re, h12im, h21re, h21im] at ha22_re
    have h11_fac : (J.a11.im - 1) * (J.a11.im + 1) = 0 := by
      calc (J.a11.im - 1) * (J.a11.im + 1)
          = -((0 * 0 - J.a11.im * J.a11.im) + (0 * 0 - 0 * 0)) - 1 := by ring
        _ = -(-1) - 1 := by rw [ha11_re]
        _ = 0 := by ring
    have h22_fac : (J.a22.im - 1) * (J.a22.im + 1) = 0 := by
      calc (J.a22.im - 1) * (J.a22.im + 1)
          = -((0 * 0 - 0 * 0) + (0 * 0 - J.a22.im * J.a22.im)) - 1 := by ring
        _ = -(-1) - 1 := by rw [ha22_re]
        _ = 0 := by ring
    rcases mul_eq_zero.mp h11_fac with h1p | h1m
    · have h1 : J.a11.im = 1 := sub_eq_zero.mp h1p
      rcases mul_eq_zero.mp h22_fac with h2p | h2m
      · have h2v : J.a22.im = 1 := sub_eq_zero.mp h2p
        left
        cases J with
        | mk a11 a12 a21 a22 =>
          cases a11; cases a12; cases a21; cases a22
          dsimp at h11re h22re h12re h12im h21re h21im h1 h2v
          subst h11re; subst h22re; subst h12re; subst h12im; subst h21re; subst h21im
          subst h1; subst h2v
          rfl
      · exfalso
        apply hsum
        rw [h1]
        calc (1 : R) + J.a22.im = J.a22.im + 1 := by ring
          _ = 0 := h2m
    · have h1 : J.a11.im = -1 := by
        calc J.a11.im = (J.a11.im + 1) - 1 := by ring
          _ = 0 - 1 := by rw [h1m]
          _ = -1 := by ring
      rcases mul_eq_zero.mp h22_fac with h2p | h2m
      · have h2v : J.a22.im = 1 := sub_eq_zero.mp h2p
        exfalso
        apply hsum
        rw [h1, h2v]
        ring
      · have h2v : J.a22.im = -1 := by
          calc J.a22.im = (J.a22.im + 1) - 1 := by ring
            _ = 0 - 1 := by rw [h2m]
            _ = -1 := by ring
        refine Or.inr (Or.inl ?_)
        cases J with
        | mk a11 a12 a21 a22 =>
          cases a11; cases a12; cases a21; cases a22
          dsimp at h11re h22re h12re h12im h21re h21im h1 h2v
          subst h11re; subst h22re; subst h12re; subst h12im; subst h21re; subst h21im
          subst h1; subst h2v
          simp [Mat2C.negI, Cpx.neg, Cpx.I, Cpx.zero]

/-! ### Part 3: Explicit Shimura quaternion algebra in signature (1, 1) -/

private theorem inRatEnd_idMat4 {F R : Type} [Field F] [Field R]
    (ι : FieldEmbed F R) (J : Mat2C R) : InRatEnd ι J idMat4 := by
  funext i j
  dsimp [mulMat4, mapMat4, idMat4]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
    simp [ι.map_zero, ι.map_one]

private theorem inRatEnd_iKMat4 {F R : Type} [Field F] [Field R]
    (ι : FieldEmbed F R) (J : Mat2C R) : InRatEnd ι J iKMat4 := by
  funext i j
  dsimp [mulMat4, mapMat4, iKMat4, fromMat2C, Mat2C.posI, Cpx.I, Cpx.zero]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
    simp [ι.map_zero, ι.map_one, ι.map_neg]

private theorem inRatEnd_tQuatMat4 {F R : Type} [Field F] [Field R]
    (ι : FieldEmbed F R) (a b : F) (J : Mat2C R)
    (h2R : (2 : R) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hP : IsPolarizedComplexStructure (ι.toFun a) (ι.toFun b) J)
    (htr : Cpx.add J.a11 J.a22 = Cpx.zero) :
    InRatEnd ι J (tQuatMat4 a b) := by
  have haR : ι.toFun a ≠ 0 := fieldEmbed_ne_zero ι ha
  have hbR : ι.toFun b ≠ 0 := fieldEmbed_ne_zero ι hb
  rcases hP with ⟨_, h11re_eq, h22re_eq, h12re_eq, h12im_eq⟩
  have h11re : J.a11.re = 0 := polarized_re_zero h2R haR h11re_eq
  have h22re : J.a22.re = 0 := polarized_re_zero h2R hbR h22re_eq
  have h22im : J.a22.im = -J.a11.im := by
    have him : J.a11.im + J.a22.im = 0 := congrArg Cpx.im htr
    calc J.a22.im = (J.a11.im + J.a22.im) - J.a11.im := by ring
      _ = 0 - J.a11.im := by rw [him]
      _ = -J.a11.im := by ring
  funext i j
  dsimp [mulMat4, mapMat4, tQuatMat4, fromMat2C]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    simp only [ι.map_zero, ι.map_neg]
    calc 0 * J.a11.re + 0 * J.a11.im + -ι.toFun b * J.a21.re + 0 * J.a21.im
        = -ι.toFun b * J.a21.re := by ring
      _ = ι.toFun a * J.a12.re := h12re_eq.symm
      _ = J.a11.re * 0 + -J.a11.im * 0 + J.a12.re * ι.toFun a + -J.a12.im * 0 := by ring
  | ⟨0, _⟩, ⟨1, _⟩ =>
    simp only [ι.map_zero, ι.map_neg]
    calc 0 * -J.a11.im + 0 * J.a11.re + -ι.toFun b * -J.a21.im + 0 * J.a21.re
        = ι.toFun b * J.a21.im := by ring
      _ = ι.toFun a * J.a12.im := h12im_eq.symm
      _ = J.a11.re * 0 + -J.a11.im * 0 + J.a12.re * 0 + -J.a12.im * -ι.toFun a := by ring
  | ⟨0, _⟩, ⟨2, _⟩ =>
    simp only [ι.map_zero, ι.map_neg, h11re, h22re]; ring
  | ⟨0, _⟩, ⟨3, _⟩ =>
    simp only [ι.map_zero, ι.map_neg, h22im]; ring
  | ⟨1, _⟩, ⟨0, _⟩ =>
    simp only [ι.map_zero]
    calc 0 * J.a11.re + 0 * J.a11.im + 0 * J.a21.re + ι.toFun b * J.a21.im
        = ι.toFun b * J.a21.im := by ring
      _ = ι.toFun a * J.a12.im := h12im_eq.symm
      _ = J.a11.im * 0 + J.a11.re * 0 + J.a12.im * ι.toFun a + J.a12.re * 0 := by ring
  | ⟨1, _⟩, ⟨1, _⟩ =>
    simp only [ι.map_zero, ι.map_neg]
    calc 0 * -J.a11.im + 0 * J.a11.re + 0 * -J.a21.im + ι.toFun b * J.a21.re
        = -(-ι.toFun b * J.a21.re) := by ring
      _ = -(ι.toFun a * J.a12.re) := by rw [h12re_eq]
      _ = J.a11.im * 0 + J.a11.re * 0 + J.a12.im * 0 + J.a12.re * -ι.toFun a := by ring
  | ⟨1, _⟩, ⟨2, _⟩ =>
    simp only [ι.map_zero, ι.map_neg, h22im]; ring
  | ⟨1, _⟩, ⟨3, _⟩ =>
    simp only [ι.map_zero, h11re, h22re]; ring
  | ⟨2, _⟩, ⟨0, _⟩ =>
    simp only [ι.map_zero, h11re, h22re]; ring
  | ⟨2, _⟩, ⟨1, _⟩ =>
    simp only [ι.map_zero, ι.map_neg, h22im]; ring
  | ⟨2, _⟩, ⟨2, _⟩ =>
    simp only [ι.map_zero, ι.map_neg]
    calc ι.toFun a * J.a12.re + 0 * J.a12.im + 0 * J.a22.re + 0 * J.a22.im
        = ι.toFun a * J.a12.re := by ring
      _ = -ι.toFun b * J.a21.re := h12re_eq
      _ = J.a21.re * -ι.toFun b + -J.a21.im * 0 + J.a22.re * 0 + -J.a22.im * 0 := by ring
  | ⟨2, _⟩, ⟨3, _⟩ =>
    simp only [ι.map_zero]
    calc ι.toFun a * -J.a12.im + 0 * J.a12.re + 0 * -J.a22.im + 0 * J.a22.re
        = -(ι.toFun a * J.a12.im) := by ring
      _ = -(ι.toFun b * J.a21.im) := by rw [h12im_eq]
      _ = J.a21.re * 0 + -J.a21.im * ι.toFun b + J.a22.re * 0 + -J.a22.im * 0 := by ring
  | ⟨3, _⟩, ⟨0, _⟩ =>
    simp only [ι.map_zero, ι.map_neg, h22im]; ring
  | ⟨3, _⟩, ⟨1, _⟩ =>
    simp only [ι.map_zero, ι.map_neg, h11re, h22re]; ring
  | ⟨3, _⟩, ⟨2, _⟩ =>
    simp only [ι.map_zero, ι.map_neg]
    calc 0 * J.a12.re + -ι.toFun a * J.a12.im + 0 * J.a22.re + 0 * J.a22.im
        = -(ι.toFun a * J.a12.im) := by ring
      _ = -(ι.toFun b * J.a21.im) := by rw [h12im_eq]
      _ = J.a21.im * -ι.toFun b + J.a21.re * 0 + J.a22.im * 0 + J.a22.re * 0 := by ring
  | ⟨3, _⟩, ⟨3, _⟩ =>
    simp only [ι.map_zero, ι.map_neg]
    calc 0 * -J.a12.im + -ι.toFun a * J.a12.re + 0 * -J.a22.im + 0 * J.a22.re
        = -(ι.toFun a * J.a12.re) := by ring
      _ = -(-ι.toFun b * J.a21.re) := by rw [h12re_eq]
      _ = J.a21.im * 0 + J.a21.re * ι.toFun b + J.a22.im * 0 + J.a22.re * 0 := by ring

private theorem tQuat_anticomm_iK {F : Type} [Field F] (a b : F) (i j : Fin 4) :
    mulMat4 (tQuatMat4 a b) iKMat4 i j = -mulMat4 iKMat4 (tQuatMat4 a b) i j := by
  dsimp [mulMat4, tQuatMat4, iKMat4, fromMat2C, Mat2C.posI, Cpx.I, Cpx.zero]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
    ring

private theorem tQuat_sq {F : Type} [Field F] (a b : F) (i j : Fin 4) :
    mulMat4 (tQuatMat4 a b) (tQuatMat4 a b) i j = -(a * b) * idMat4 i j := by
  dsimp [mulMat4, tQuatMat4, idMat4]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
    simp only [↓reduceIte]; ring
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ =>
    simp

private theorem quat_basis_linIndep {F : Type} [Field F] {a b : F} (ha : a ≠ 0) :
    IsLinIndep4 idMat4 iKMat4 (tQuatMat4 a b) (mulMat4 iKMat4 (tQuatMat4 a b)) := by
  intro c0 c1 c2 c3 h
  have h00 := congrFun (congrFun h 0) 0
  have h10 := congrFun (congrFun h 1) 0
  have h20 := congrFun (congrFun h 2) 0
  have h30 := congrFun (congrFun h 3) 0
  simp [linComb4, idMat4, iKMat4, tQuatMat4, mulMat4, fromMat2C, Mat2C.posI, Cpx.I, Cpx.zero]
    at h00 h10 h20 h30
  exact ⟨h00, h10, h20.resolve_right ha, h30.resolve_right ha⟩

private theorem tQuat_not_comm_iK {F : Type} [Field F] {a b : F}
    (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) :
    mulMat4 (tQuatMat4 a b) iKMat4 ≠ mulMat4 iKMat4 (tQuatMat4 a b) := by
  intro heq
  have h30 := congrFun (congrFun heq 3) 0
  simp only [mulMat4, tQuatMat4, iKMat4, fromMat2C, Mat2C.posI, Cpx.I, Cpx.zero,
    mul_zero, add_zero, zero_add, mul_one, one_mul] at h30
  have hprod : (2 : F) * a = 0 := by
    calc (2 : F) * a = a - (-a) := by ring
      _ = a - a := by rw [h30]
      _ = 0 := by ring
  exact ha ((mul_eq_zero.mp hprod).resolve_left h2)

/-! ### Part 4: Full M_2(C(F)) in signature (2, 0) / (0, 2) and universal obstruction -/

private def matE11 {F : Type} [Field F] : Mat2C F := ⟨Cpx.one, Cpx.zero, Cpx.zero, Cpx.zero⟩
private def matE12 {F : Type} [Field F] : Mat2C F := ⟨Cpx.zero, Cpx.one, Cpx.zero, Cpx.zero⟩
private def matE21 {F : Type} [Field F] : Mat2C F := ⟨Cpx.zero, Cpx.zero, Cpx.one, Cpx.zero⟩
private def matE22 {F : Type} [Field F] : Mat2C F := ⟨Cpx.zero, Cpx.zero, Cpx.zero, Cpx.one⟩

private theorem fromMat2C_inRatEnd_posI {F R : Type} [Field F] [Field R]
    (ι : FieldEmbed F R) (M : Mat2C F) :
    InRatEnd ι (Mat2C.posI (R := R)) (fromMat2C M) := by
  funext i j
  dsimp [mulMat4, mapMat4, fromMat2C, Mat2C.posI, Cpx.I, Cpx.zero]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
    simp only [ι.map_neg]; ring

private theorem fromMat2C_inRatEnd_negI {F R : Type} [Field F] [Field R]
    (ι : FieldEmbed F R) (M : Mat2C F) :
    InRatEnd ι (Mat2C.negI (R := R)) (fromMat2C M) := by
  funext i j
  dsimp [mulMat4, mapMat4, fromMat2C, Mat2C.negI, Cpx.neg, Cpx.I, Cpx.zero]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
    simp only [ι.map_neg]; ring

private theorem matUnits_linIndep {F : Type} [Field F] :
    IsLinIndep4 (fromMat2C (matE11 (F := F))) (fromMat2C (matE12 (F := F)))
      (fromMat2C (matE21 (F := F))) (fromMat2C (matE22 (F := F))) := by
  intro c0 c1 c2 c3 h
  have h00 := congrFun (congrFun h 0) 0
  have h02 := congrFun (congrFun h 0) 2
  have h20 := congrFun (congrFun h 2) 0
  have h22 := congrFun (congrFun h 2) 2
  dsimp [linComb4, fromMat2C, matE11, matE12, matE21, matE22, Cpx.one, Cpx.zero]
    at h00 h02 h20 h22
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc c0 = c0 * 1 + c1 * 0 + c2 * 0 + c3 * 0 := by ring
      _ = 0 := h00
  · calc c1 = c0 * 0 + c1 * 1 + c2 * 0 + c3 * 0 := by ring
      _ = 0 := h02
  · calc c2 = c0 * 0 + c1 * 0 + c2 * 1 + c3 * 0 := by ring
      _ = 0 := h20
  · calc c3 = c0 * 0 + c1 * 0 + c2 * 0 + c3 * 1 := by ring
      _ = 0 := h22

private theorem matE12_not_comm_matE21 {F : Type} [Field F] :
    mulMat4 (fromMat2C (matE12 (F := F))) (fromMat2C (matE21 (F := F))) ≠
    mulMat4 (fromMat2C (matE21 (F := F))) (fromMat2C (matE12 (F := F))) := by
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  dsimp [mulMat4, fromMat2C, matE12, matE21, Cpx.one, Cpx.zero] at h00
  have h10 : (1 : F) = 0 := by
    calc (1 : F) = 0 * 0 + -0 * 0 + 1 * 1 + -0 * 0 := by ring
      _ = 0 * 0 + -0 * 0 + 0 * 0 + -0 * 0 := h00
      _ = 0 := by ring
  exact one_ne_zero h10

private theorem universal_obstruction (F R : Type) [Field F] [Field R]
    (ι : FieldEmbed F R) (a b : F) (J : Mat2C R)
    (h2F : (2 : F) ≠ 0) (h2R : (2 : R) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hP : IsPolarizedComplexStructure (ι.toFun a) (ι.toFun b) J) :
    (∃ M0 M1 M2 M3 : Mat4 F,
      InRatEnd ι J M0 ∧ InRatEnd ι J M1 ∧ InRatEnd ι J M2 ∧ InRatEnd ι J M3 ∧
      IsLinIndep4 M0 M1 M2 M3) ∧
    (∃ M N : Mat4 F,
      InRatEnd ι J M ∧ InRatEnd ι J N ∧ mulMat4 M N ≠ mulMat4 N M) := by
  have haR : ι.toFun a ≠ 0 := fieldEmbed_ne_zero ι ha
  have hbR : ι.toFun b ≠ 0 := fieldEmbed_ne_zero ι hb
  rcases classify_polarized_J R (ι.toFun a) (ι.toFun b) J h2R haR hbR hP with
    rfl | rfl | htr
  · exact ⟨⟨fromMat2C matE11, fromMat2C matE12, fromMat2C matE21, fromMat2C matE22,
      fromMat2C_inRatEnd_posI ι matE11, fromMat2C_inRatEnd_posI ι matE12,
      fromMat2C_inRatEnd_posI ι matE21, fromMat2C_inRatEnd_posI ι matE22,
      matUnits_linIndep⟩,
      ⟨fromMat2C matE12, fromMat2C matE21,
      fromMat2C_inRatEnd_posI ι matE12, fromMat2C_inRatEnd_posI ι matE21,
      matE12_not_comm_matE21⟩⟩
  · exact ⟨⟨fromMat2C matE11, fromMat2C matE12, fromMat2C matE21, fromMat2C matE22,
      fromMat2C_inRatEnd_negI ι matE11, fromMat2C_inRatEnd_negI ι matE12,
      fromMat2C_inRatEnd_negI ι matE21, fromMat2C_inRatEnd_negI ι matE22,
      matUnits_linIndep⟩,
      ⟨fromMat2C matE12, fromMat2C matE21,
      fromMat2C_inRatEnd_negI ι matE12, fromMat2C_inRatEnd_negI ι matE21,
      matE12_not_comm_matE21⟩⟩
  · have hT := inRatEnd_tQuatMat4 ι a b J h2R ha hb hP htr
    have hI := inRatEnd_iKMat4 ι J
    exact ⟨⟨idMat4, iKMat4, tQuatMat4 a b, mulMat4 iKMat4 (tQuatMat4 a b),
      inRatEnd_idMat4 ι J, hI, hT, inRatEnd_mul ι J hI hT, quat_basis_linIndep ha⟩,
      ⟨tQuatMat4 a b, iKMat4, hT, hI, tQuat_not_comm_iK h2F ha⟩⟩

/-! ### Part 5: Genus g = 1 contrast (elliptic curves with CM) -/

private theorem genus1_comm_iff (F : Type) [Field F] (M : Mat2 F) :
    mulMat2 M iKMat2 = mulMat2 iKMat2 M ↔ ∃ z : Cpx F, M = fromCpx z := by
  constructor
  · intro hcomm
    have h00 := congrFun (congrFun hcomm 0) 0
    have h01 := congrFun (congrFun hcomm 0) 1
    simp [mulMat2, iKMat2] at h00 h01
    have h11_eq : M 1 1 = M 0 0 := by
      calc M 1 1 = -(-M 1 1) := by ring
        _ = -(-M 0 0) := by rw [← h01]
        _ = M 0 0 := by ring
    refine ⟨⟨M 0 0, M 1 0⟩, ?_⟩
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact h00
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => exact h11_eq
  · rintro ⟨z, rfl⟩
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      simp [mulMat2, fromCpx, iKMat2]

private theorem genus1_comm_all (F : Type) [Field F] (M N : Mat2 F)
    (hM : mulMat2 M iKMat2 = mulMat2 iKMat2 M)
    (hN : mulMat2 N iKMat2 = mulMat2 iKMat2 N) :
    mulMat2 M N = mulMat2 N M := by
  rcases (genus1_comm_iff F M).mp hM with ⟨z, rfl⟩
  rcases (genus1_comm_iff F N).mp hN with ⟨w, rfl⟩
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
    dsimp [mulMat2, fromCpx]; ring

theorem main_proof :
    (∀ (R : Type) [Field R] (a b : R) (J : Mat2C R),
      (2 : R) ≠ 0 -> a ≠ 0 -> b ≠ 0 -> IsPolarizedComplexStructure a b J ->
      J = Mat2C.posI ∨ J = Mat2C.negI ∨ Cpx.add J.a11 J.a22 = Cpx.zero) ∧
    (∀ (F R : Type) [Field F] [Field R] (ι : FieldEmbed F R) (a b : F) (J : Mat2C R),
      (2 : F) ≠ 0 -> (2 : R) ≠ 0 -> a ≠ 0 -> b ≠ 0 ->
      IsPolarizedComplexStructure (ι.toFun a) (ι.toFun b) J ->
      Cpx.add J.a11 J.a22 = Cpx.zero ->
      InRatEnd ι J idMat4 ∧
      InRatEnd ι J iKMat4 ∧
      InRatEnd ι J (tQuatMat4 a b) ∧
      InRatEnd ι J (mulMat4 iKMat4 (tQuatMat4 a b)) ∧
      (∀ i j : Fin 4, mulMat4 (tQuatMat4 a b) iKMat4 i j = -mulMat4 iKMat4 (tQuatMat4 a b) i j) ∧
      (∀ i j : Fin 4, mulMat4 (tQuatMat4 a b) (tQuatMat4 a b) i j = -(a * b) * idMat4 i j) ∧
      IsLinIndep4 idMat4 iKMat4 (tQuatMat4 a b) (mulMat4 iKMat4 (tQuatMat4 a b))) ∧
    (∀ (F R : Type) [Field F] [Field R] (ι : FieldEmbed F R) (a b : F) (J : Mat2C R),
      (2 : F) ≠ 0 -> (2 : R) ≠ 0 -> a ≠ 0 -> b ≠ 0 ->
      IsPolarizedComplexStructure (ι.toFun a) (ι.toFun b) J ->
      (∃ M0 M1 M2 M3 : Mat4 F,
        InRatEnd ι J M0 ∧ InRatEnd ι J M1 ∧ InRatEnd ι J M2 ∧ InRatEnd ι J M3 ∧
        IsLinIndep4 M0 M1 M2 M3) ∧
      (∃ M N : Mat4 F,
        InRatEnd ι J M ∧ InRatEnd ι J N ∧ mulMat4 M N ≠ mulMat4 N M)) ∧
    (∀ (F : Type) [Field F] (M : Mat2 F),
      (mulMat2 M iKMat2 = mulMat2 iKMat2 M ↔ ∃ z : Cpx F, M = fromCpx z) ∧
      (∀ N : Mat2 F, mulMat2 M iKMat2 = mulMat2 iKMat2 M ->
        mulMat2 N iKMat2 = mulMat2 iKMat2 N -> mulMat2 M N = mulMat2 N M)) := by
  refine ⟨classify_polarized_J, ?_, universal_obstruction, ?_⟩
  · intro F R _ _ ι a b J _ h2R ha hb hP htr
    have hT := inRatEnd_tQuatMat4 ι a b J h2R ha hb hP htr
    have hI := inRatEnd_iKMat4 ι J
    exact ⟨inRatEnd_idMat4 ι J, hI, hT, inRatEnd_mul ι J hI hT,
      tQuat_anticomm_iK a b, tQuat_sq a b, quat_basis_linIndep ha⟩
  · intro F _ M
    exact ⟨genus1_comm_iff F M, genus1_comm_all F M⟩

end OMA.P_mo_287434

theorem OMA.solution : type_of% @OMA.S_mo_287434.main :=
  OMA.P_mo_287434.main_proof

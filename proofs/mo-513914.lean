import OMAStatements.S_mo_513914

namespace OMA.P_mo_513914

open OMA.S_mo_513914

/-! ### Helper lemmas for 2x2 matrices and SL_2(F) -/

private theorem mat2_ext {F : Type} {X Y : Mat2 F}
    (h11 : X.a11 = Y.a11) (h12 : X.a12 = Y.a12)
    (h21 : X.a21 = Y.a21) (h22 : X.a22 = Y.a22) : X = Y := by
  cases X; cases Y; simp_all

private theorem sl2_ext {F : Type} [Sub F] [Mul F] [One F] {A B : SL2 F}
    (h : A.mat = B.mat) : A = B := by
  cases A; cases B; cases h; rfl

private theorem sq_eq_one_iff {F : Type} [Field F] {c : F} (hc : c * c = 1) :
    c = 1 ∨ c = -1 := by
  have h : (c - 1) * (c + 1) = 0 := by
    calc (c - 1) * (c + 1) = c * c - 1 := by ring
      _ = 1 - 1 := by rw [hc]
      _ = 0 := by ring
  rcases mul_eq_zero.mp h with h1 | h2
  · left
    calc c = (c - 1) + 1 := by ring
      _ = 0 + 1 := by rw [h1]
      _ = 1 := by ring
  · right
    calc c = (c + 1) - 1 := by ring
      _ = 0 - 1 := by rw [h2]
      _ = -1 := by ring

private theorem det2_matMul {F : Type} [CommRing F] (X Y : Mat2 F) :
    det2 (matMul X Y) = det2 X * det2 Y := by
  dsimp only [det2, matMul]
  ring

private theorem det2_matTrans {F : Type} [CommRing F] (X : Mat2 F) :
    det2 (matTrans X) = det2 X := by
  dsimp only [det2, matTrans]
  ring

private theorem matMul_assoc {F : Type} [CommRing F] (X Y Z : Mat2 F) :
    matMul (matMul X Y) Z = matMul X (matMul Y Z) := by
  apply mat2_ext <;> dsimp only [matMul] <;> ring

private theorem matMul_one {F : Type} [CommRing F] (X : Mat2 F) :
    matMul X (matOne F) = X := by
  apply mat2_ext <;> dsimp only [matMul, matOne] <;> ring

private theorem one_matMul {F : Type} [CommRing F] (X : Mat2 F) :
    matMul (matOne F) X = X := by
  apply mat2_ext <;> dsimp only [matMul, matOne] <;> ring

private theorem matTrans_matMul {F : Type} [CommRing F] (X Y : Mat2 F) :
    matTrans (matMul X Y) = matMul (matTrans Y) (matTrans X) := by
  apply mat2_ext <;> dsimp only [matTrans, matMul] <;> ring

private theorem mat2_adj {F : Type} [CommRing F] (A : SL2 F) :
    let adj : Mat2 F := ⟨A.mat.a22, -A.mat.a12, -A.mat.a21, A.mat.a11⟩
    matMul adj A.mat = matOne F ∧ matMul A.mat adj = matOne F := by
  have hA := A.det_eq_one
  dsimp only [det2] at hA
  constructor
  · apply mat2_ext <;> dsimp only [matMul, matOne]
    · calc A.mat.a22 * A.mat.a11 + -A.mat.a12 * A.mat.a21
          = A.mat.a11 * A.mat.a22 - A.mat.a12 * A.mat.a21 := by ring
        _ = 1 := hA
    · ring
    · ring
    · calc -A.mat.a21 * A.mat.a12 + A.mat.a11 * A.mat.a22
          = A.mat.a11 * A.mat.a22 - A.mat.a12 * A.mat.a21 := by ring
        _ = 1 := hA
  · apply mat2_ext <;> dsimp only [matMul, matOne]
    · calc A.mat.a11 * A.mat.a22 + A.mat.a12 * -A.mat.a21
          = A.mat.a11 * A.mat.a22 - A.mat.a12 * A.mat.a21 := by ring
        _ = 1 := hA
    · ring
    · ring
    · calc A.mat.a21 * -A.mat.a12 + A.mat.a22 * A.mat.a11
          = A.mat.a11 * A.mat.a22 - A.mat.a12 * A.mat.a21 := by ring
        _ = 1 := hA

/-! ### Part 1: Tensor-product central homomorphism and its kernel -/

private theorem part1 (F : Type) [Field F] :
    (∀ (A B : SL2 F) (X : Mat2 F), det2 (phiAction A B X) = det2 X) ∧
    (∀ (A₁ A₂ B₁ B₂ : SL2 F) (X : Mat2 F),
      phiAction (sl2Mul A₁ A₂) (sl2Mul B₁ B₂) X = phiAction A₁ B₁ (phiAction A₂ B₂ X)) ∧
    (∀ (X : Mat2 F), phiAction (sl2One F) (sl2One F) X = X) ∧
    (∀ (A B : SL2 F),
      (∀ X : Mat2 F, phiAction A B X = X) ↔
      ((A = sl2One F ∧ B = sl2One F) ∨ (A = sl2NegOne F ∧ B = sl2NegOne F))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B X
    dsimp only [phiAction]
    rw [det2_matMul, det2_matMul, det2_matTrans, A.det_eq_one, B.det_eq_one]
    ring
  · intro A₁ A₂ B₁ B₂ X
    dsimp only [phiAction, sl2Mul]
    rw [matTrans_matMul]
    simp only [matMul_assoc]
  · intro X
    dsimp only [phiAction, sl2One]
    have ht : matTrans (matOne F) = matOne F := rfl
    rw [ht, one_matMul, matMul_one]
  · intro A B
    constructor
    · intro h
      have hI : matMul A.mat (matTrans B.mat) = matOne F := by
        have h1 := h (matOne F)
        dsimp only [phiAction] at h1
        rw [matMul_one] at h1
        exact h1
      have hBA : matMul (matTrans B.mat) A.mat = matOne F := by
        let adj : Mat2 F := ⟨A.mat.a22, -A.mat.a12, -A.mat.a21, A.mat.a11⟩
        have hadj := mat2_adj A
        have hBt : matTrans B.mat = adj := by
          calc matTrans B.mat = matMul (matOne F) (matTrans B.mat) := (one_matMul _).symm
            _ = matMul (matMul adj A.mat) (matTrans B.mat) := by rw [hadj.1]
            _ = matMul adj (matMul A.mat (matTrans B.mat)) := matMul_assoc _ _ _
            _ = matMul adj (matOne F) := by rw [hI]
            _ = adj := matMul_one _
        rw [hBt]
        exact hadj.1
      have hcomm : ∀ X : Mat2 F, matMul A.mat X = matMul X A.mat := fun X => by
        calc matMul A.mat X
            = matMul (matMul A.mat X) (matOne F) := (matMul_one _).symm
          _ = matMul (matMul A.mat X) (matMul (matTrans B.mat) A.mat) := by rw [hBA]
          _ = matMul (matMul (matMul A.mat X) (matTrans B.mat)) A.mat := (matMul_assoc _ _ _).symm
          _ = matMul X A.mat := by have hX := h X; dsimp only [phiAction] at hX; rw [hX]
      have hE11 := hcomm (matE11 F)
      have h12 : A.mat.a12 = 0 := by
        have h1 := congrArg Mat2.a12 hE11
        dsimp only [matMul, matE11] at h1
        calc A.mat.a12 = 0 + A.mat.a12 * 1 := by ring
          _ = 1 * A.mat.a12 + 0 * A.mat.a22 := by ring
          _ = A.mat.a11 * 0 + A.mat.a12 * 0 := h1.symm
          _ = 0 := by ring
      have h21 : A.mat.a21 = 0 := by
        have h1 := congrArg Mat2.a21 hE11
        dsimp only [matMul, matE11] at h1
        calc A.mat.a21 = A.mat.a21 * 1 + A.mat.a22 * 0 := by ring
          _ = 0 * A.mat.a11 + 0 * A.mat.a21 := h1
          _ = 0 := by ring
      have hE12 := hcomm ⟨0, 1, 0, 0⟩
      have h11_22 : A.mat.a11 = A.mat.a22 := by
        have h1 := congrArg Mat2.a12 hE12
        dsimp only [matMul] at h1
        calc A.mat.a11 = A.mat.a11 * 1 + A.mat.a12 * 0 := by ring
          _ = 0 * A.mat.a12 + 1 * A.mat.a22 := h1
          _ = A.mat.a22 := by ring
      have hsq : A.mat.a11 * A.mat.a11 = 1 := by
        have hdet := A.det_eq_one
        dsimp only [det2] at hdet
        rw [h12, h21, ← h11_22] at hdet
        calc A.mat.a11 * A.mat.a11 = A.mat.a11 * A.mat.a11 - 0 * 0 := by ring
          _ = 1 := hdet
      rcases sq_eq_one_iff hsq with hpos | hneg
      · left
        have hAeq : A = sl2One F := by
          apply sl2_ext
          apply mat2_ext
          · exact hpos
          · exact h12
          · exact h21
          · rw [← h11_22, hpos]; rfl
        have hBeq : B = sl2One F := by
          rw [hAeq] at hI
          dsimp only [sl2One] at hI
          rw [one_matMul] at hI
          apply sl2_ext
          apply mat2_ext <;> dsimp only [sl2One]
          · have h1 := congrArg Mat2.a11 hI; exact h1
          · have h1 := congrArg Mat2.a21 hI; exact h1
          · have h1 := congrArg Mat2.a12 hI; exact h1
          · have h1 := congrArg Mat2.a22 hI; exact h1
        exact ⟨hAeq, hBeq⟩
      · right
        have hAeq : A = sl2NegOne F := by
          apply sl2_ext
          apply mat2_ext
          · exact hneg
          · rw [h12]; dsimp only [sl2NegOne, matNeg, matOne]; ring
          · rw [h21]; dsimp only [sl2NegOne, matNeg, matOne]; ring
          · rw [← h11_22, hneg]; rfl
        have hBeq : B = sl2NegOne F := by
          rw [hAeq] at hI
          dsimp only [sl2NegOne, matNeg, matOne, matMul, matTrans] at hI
          apply sl2_ext
          apply mat2_ext <;> dsimp only [sl2NegOne, matNeg, matOne]
          · have h1 := congrArg Mat2.a11 hI; dsimp only at h1
            calc B.mat.a11 = -((-1) * B.mat.a11 + (-0) * B.mat.a12) := by ring
              _ = -1 := by rw [h1]
          · have h1 := congrArg Mat2.a21 hI; dsimp only at h1
            calc B.mat.a12 = -((-0) * B.mat.a11 + (-1) * B.mat.a12) := by ring
              _ = -0 := by rw [h1]
          · have h1 := congrArg Mat2.a12 hI; dsimp only at h1
            calc B.mat.a21 = -((-1) * B.mat.a21 + (-0) * B.mat.a22) := by ring
              _ = -0 := by rw [h1]
          · have h1 := congrArg Mat2.a22 hI; dsimp only at h1
            calc B.mat.a22 = -((-0) * B.mat.a21 + (-1) * B.mat.a22) := by ring
              _ = -1 := by rw [h1]
        exact ⟨hAeq, hBeq⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) X
      · apply mat2_ext <;> dsimp only [phiAction, sl2One, matMul, matTrans, matOne] <;> ring
      · apply mat2_ext <;> dsimp only [phiAction, sl2NegOne, matMul, matTrans, matNeg, matOne] <;> ring

/-! ### Part 2: Outer involution swapping factors and C_7 degeneration -/

private theorem part2 (F : Type) [Field F] :
    (∀ (X : Mat2 F), det2 (matTrans X) = det2 X) ∧
    (∀ (X : Mat2 F), matTrans (matTrans X) = X) ∧
    (∀ (A B : SL2 F) (X : Mat2 F),
      matTrans (phiAction A B (matTrans X)) = phiAction B A X) ∧
    (∀ (A B : SL2 F) (X : Mat2 F),
      det2 (phiAction A B X) = 0 ↔ det2 X = 0) := by
  refine ⟨det2_matTrans, ?_, ?_, ?_⟩
  · intro X
    apply mat2_ext <;> rfl
  · intro A B X
    apply mat2_ext <;> dsimp only [phiAction, matMul, matTrans] <;> ring
  · intro A B X
    rw [(part1 F).1 A B X]

/-! ### Part 3: Geometric-to-factor dictionary (Aschbacher classes C_1 and C_2) -/

private theorem part3 (F : Type) [Field F] :
    (∀ (A B : SL2 F),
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
  · -- Singular 1-space <E_11> <-> B x B
    intro A B
    constructor
    · rintro ⟨c, hc, hE⟩
      have h11 : A.mat.a11 * B.mat.a11 = c := by
        have h := congrArg Mat2.a11 hE
        dsimp only [phiAction, matMul, matTrans, matE11, matSmul] at h
        calc A.mat.a11 * B.mat.a11
            = (A.mat.a11 * 1 + A.mat.a12 * 0) * B.mat.a11 +
              (A.mat.a11 * 0 + A.mat.a12 * 0) * B.mat.a12 := by ring
          _ = c * 1 := h
          _ = c := by ring
      have h12 : A.mat.a11 * B.mat.a21 = 0 := by
        have h := congrArg Mat2.a12 hE
        dsimp only [phiAction, matMul, matTrans, matE11, matSmul] at h
        calc A.mat.a11 * B.mat.a21
            = (A.mat.a11 * 1 + A.mat.a12 * 0) * B.mat.a21 +
              (A.mat.a11 * 0 + A.mat.a12 * 0) * B.mat.a22 := by ring
          _ = c * 0 := h
          _ = 0 := by ring
      have h21 : A.mat.a21 * B.mat.a11 = 0 := by
        have h := congrArg Mat2.a21 hE
        dsimp only [phiAction, matMul, matTrans, matE11, matSmul] at h
        calc A.mat.a21 * B.mat.a11
            = (A.mat.a21 * 1 + A.mat.a22 * 0) * B.mat.a11 +
              (A.mat.a21 * 0 + A.mat.a22 * 0) * B.mat.a12 := by ring
          _ = c * 0 := h
          _ = 0 := by ring
      have ha11 : A.mat.a11 ≠ 0 := fun h0 => hc (by rw [← h11, h0]; ring)
      have hb11 : B.mat.a11 ≠ 0 := fun h0 => hc (by rw [← h11, h0]; ring)
      constructor
      · dsimp only [IsUpperTri]
        rcases mul_eq_zero.mp h21 with h | h
        · exact h
        · exact absurd h hb11
      · dsimp only [IsUpperTri]
        rcases mul_eq_zero.mp h12 with h | h
        · exact absurd h ha11
        · exact h
    · rintro ⟨hA, hB⟩
      dsimp only [IsUpperTri] at hA hB
      have ha11 : A.mat.a11 ≠ 0 := fun h0 => by
        have hdet := A.det_eq_one
        dsimp only [det2] at hdet
        rw [h0, hA] at hdet
        have : (0 : F) = 1 := by
          calc (0 : F) = 0 * A.mat.a22 - A.mat.a12 * 0 := by ring
            _ = 1 := hdet
        exact zero_ne_one this
      have hb11 : B.mat.a11 ≠ 0 := fun h0 => by
        have hdet := B.det_eq_one
        dsimp only [det2] at hdet
        rw [h0, hB] at hdet
        have : (0 : F) = 1 := by
          calc (0 : F) = 0 * B.mat.a22 - B.mat.a12 * 0 := by ring
            _ = 1 := hdet
        exact zero_ne_one this
      refine ⟨A.mat.a11 * B.mat.a11, mul_ne_zero ha11 hb11, ?_⟩
      apply mat2_ext <;> dsimp only [phiAction, matMul, matTrans, matE11, matSmul]
      · ring
      · rw [hB]; ring
      · rw [hA]; ring
      · rw [hA, hB]; ring
  · -- W_L totally singular
    intro X ⟨h21, h22⟩
    dsimp only [det2]
    rw [h21, h22]; ring
  · -- W_R totally singular
    intro X ⟨h12, h22⟩
    dsimp only [det2]
    rw [h12, h22]; ring
  · -- W_R <-> tau(W_L)
    intro X
    rfl
  · -- Stabilizer of W_L <-> B x SL_2(F)
    intro A B
    constructor
    · intro h
      have h1 := h ⟨1, 0, 0, 0⟩ ⟨rfl, rfl⟩
      have h2 := h ⟨0, 1, 0, 0⟩ ⟨rfl, rfl⟩
      dsimp only [InWL, phiAction, matMul, matTrans] at h1 h2
      have hb11 : A.mat.a21 * B.mat.a11 = 0 := by
        calc A.mat.a21 * B.mat.a11
            = (A.mat.a21 * 1 + A.mat.a22 * 0) * B.mat.a11 +
              (A.mat.a21 * 0 + A.mat.a22 * 0) * B.mat.a12 := by ring
          _ = 0 := h1.1
      have hb21 : A.mat.a21 * B.mat.a21 = 0 := by
        calc A.mat.a21 * B.mat.a21
            = (A.mat.a21 * 1 + A.mat.a22 * 0) * B.mat.a21 +
              (A.mat.a21 * 0 + A.mat.a22 * 0) * B.mat.a22 := by ring
          _ = 0 := h1.2
      have hb12 : A.mat.a21 * B.mat.a12 = 0 := by
        calc A.mat.a21 * B.mat.a12
            = (A.mat.a21 * 0 + A.mat.a22 * 0) * B.mat.a11 +
              (A.mat.a21 * 1 + A.mat.a22 * 0) * B.mat.a12 := by ring
          _ = 0 := h2.1
      have hb22 : A.mat.a21 * B.mat.a22 = 0 := by
        calc A.mat.a21 * B.mat.a22
            = (A.mat.a21 * 0 + A.mat.a22 * 0) * B.mat.a21 +
              (A.mat.a21 * 1 + A.mat.a22 * 0) * B.mat.a22 := by ring
          _ = 0 := h2.2
      have hBdet := B.det_eq_one
      dsimp only [det2] at hBdet
      dsimp only [IsUpperTri]
      calc A.mat.a21 = A.mat.a21 * 1 := by ring
        _ = A.mat.a21 * (B.mat.a11 * B.mat.a22 - B.mat.a12 * B.mat.a21) := by rw [hBdet]
        _ = (A.mat.a21 * B.mat.a11) * B.mat.a22 - (A.mat.a21 * B.mat.a12) * B.mat.a21 := by ring
        _ = 0 * B.mat.a22 - 0 * B.mat.a21 := by rw [hb11, hb12]
        _ = 0 := by ring
    · intro hA X ⟨h21, h22⟩
      dsimp only [IsUpperTri] at hA
      dsimp only [InWL, phiAction, matMul, matTrans]
      constructor <;> rw [hA, h21, h22] <;> ring
  · -- Stabilizer of W_R <-> SL_2(F) x B
    intro A B
    constructor
    · intro h
      have h1 := h ⟨1, 0, 0, 0⟩ ⟨rfl, rfl⟩
      have h2 := h ⟨0, 0, 1, 0⟩ ⟨rfl, rfl⟩
      dsimp only [InWR, phiAction, matMul, matTrans] at h1 h2
      have ha11 : B.mat.a21 * A.mat.a11 = 0 := by
        calc B.mat.a21 * A.mat.a11
            = (A.mat.a11 * 1 + A.mat.a12 * 0) * B.mat.a21 +
              (A.mat.a11 * 0 + A.mat.a12 * 0) * B.mat.a22 := by ring
          _ = 0 := h1.1
      have ha21 : B.mat.a21 * A.mat.a21 = 0 := by
        calc B.mat.a21 * A.mat.a21
            = (A.mat.a21 * 1 + A.mat.a22 * 0) * B.mat.a21 +
              (A.mat.a21 * 0 + A.mat.a22 * 0) * B.mat.a22 := by ring
          _ = 0 := h1.2
      have ha12 : B.mat.a21 * A.mat.a12 = 0 := by
        calc B.mat.a21 * A.mat.a12
            = (A.mat.a11 * 0 + A.mat.a12 * 1) * B.mat.a21 +
              (A.mat.a11 * 0 + A.mat.a12 * 0) * B.mat.a22 := by ring
          _ = 0 := h2.1
      have ha22 : B.mat.a21 * A.mat.a22 = 0 := by
        calc B.mat.a21 * A.mat.a22
            = (A.mat.a21 * 0 + A.mat.a22 * 1) * B.mat.a21 +
              (A.mat.a21 * 0 + A.mat.a22 * 0) * B.mat.a22 := by ring
          _ = 0 := h2.2
      have hAdet := A.det_eq_one
      dsimp only [det2] at hAdet
      dsimp only [IsUpperTri]
      calc B.mat.a21 = B.mat.a21 * 1 := by ring
        _ = B.mat.a21 * (A.mat.a11 * A.mat.a22 - A.mat.a12 * A.mat.a21) := by rw [hAdet]
        _ = (B.mat.a21 * A.mat.a11) * A.mat.a22 - (B.mat.a21 * A.mat.a12) * A.mat.a21 := by ring
        _ = 0 * A.mat.a22 - 0 * A.mat.a21 := by rw [ha11, ha12]
        _ = 0 := by ring
    · intro hB X ⟨h12, h22⟩
      dsimp only [IsUpperTri] at hB
      dsimp only [InWR, phiAction, matMul, matTrans]
      constructor <;> rw [hB, h12, h22] <;> ring
  · -- Stabilizer of nondegenerate 1-space <I_2> <-> diagonal subgroup A B^T = +- I_2
    intro A B
    constructor
    · rintro ⟨c, _, hI⟩
      have hdet : det2 (phiAction A B (matOne F)) = det2 (matSmul c (matOne F)) :=
        congrArg det2 hI
      rw [(part1 F).1 A B (matOne F)] at hdet
      have hcsq : c * c = 1 := by
        dsimp only [det2, matSmul, matOne] at hdet
        calc c * c = (c * 1) * (c * 1) - (c * 0) * (c * 0) := by ring
          _ = 1 * 1 - 0 * 0 := hdet.symm
          _ = 1 := by ring
      dsimp only [phiAction] at hI
      rw [matMul_one] at hI
      rcases sq_eq_one_iff hcsq with h1 | hm1
      · left
        rw [hI, h1]
        apply mat2_ext <;> dsimp only [matSmul, matOne] <;> ring
      · right
        rw [hI, hm1]
        apply mat2_ext <;> dsimp only [matSmul, matNeg, matOne] <;> ring
    · rintro (h1 | hm1)
      · refine ⟨1, one_ne_zero, ?_⟩
        dsimp only [phiAction]
        rw [matMul_one, h1]
        apply mat2_ext <;> dsimp only [matSmul, matOne] <;> ring
      · refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_⟩
        dsimp only [phiAction]
        rw [matMul_one, hm1]
        apply mat2_ext <;> dsimp only [matSmul, matNeg, matOne] <;> ring
  · -- Orthogonal decomposition M_2(F) = H_1 perp H_2
    intro X₁ X₂ ⟨h12, h21⟩ ⟨h11, h22⟩
    dsimp only [det2, matAdd]
    rw [h12, h21, h11, h22]; ring
  · -- Diagonal / anti-diagonal pairs preserve H_1 and H_2
    intro A B X hAB
    rcases hAB with ⟨⟨ha12, ha21⟩, ⟨hb12, hb21⟩⟩ | ⟨⟨ha11, ha22⟩, ⟨hb11, hb22⟩⟩
    · constructor
      · intro ⟨hx12, hx21⟩
        dsimp only [IsDiag, phiAction, matMul, matTrans]
        constructor
        · rw [ha12, hb21, hx12]; ring
        · rw [ha21, hb12, hx21]; ring
      · intro ⟨hx11, hx22⟩
        dsimp only [IsAntiDiag, phiAction, matMul, matTrans]
        constructor
        · rw [ha12, hb12, hx11]; ring
        · rw [ha21, hb21, hx22]; ring
    · constructor
      · intro ⟨hx12, hx21⟩
        dsimp only [IsDiag, phiAction, matMul, matTrans]
        constructor
        · rw [ha11, hb22, hx21]; ring
        · rw [ha22, hb11, hx12]; ring
      · intro ⟨hx11, hx22⟩
        dsimp only [IsAntiDiag, phiAction, matMul, matTrans]
        constructor
        · rw [ha11, hb11, hx22]; ring
        · rw [ha22, hb22, hx11]; ring
  · -- Mixed diagonal/anti-diagonal pairs swap H_1 and H_2
    intro A B X hAB
    rcases hAB with ⟨⟨ha12, ha21⟩, ⟨hb11, hb22⟩⟩ | ⟨⟨ha11, ha22⟩, ⟨hb12, hb21⟩⟩
    · constructor
      · intro ⟨hx12, hx21⟩
        dsimp only [IsAntiDiag, phiAction, matMul, matTrans]
        constructor
        · rw [ha12, hb11, hx12]; ring
        · rw [ha21, hb22, hx21]; ring
      · intro ⟨hx11, hx22⟩
        dsimp only [IsDiag, phiAction, matMul, matTrans]
        constructor
        · rw [ha12, hb22, hx11]; ring
        · rw [ha21, hb11, hx22]; ring
    · constructor
      · intro ⟨hx12, hx21⟩
        dsimp only [IsAntiDiag, phiAction, matMul, matTrans]
        constructor
        · rw [ha11, hb12, hx21]; ring
        · rw [ha22, hb21, hx12]; ring
      · intro ⟨hx11, hx22⟩
        dsimp only [IsDiag, phiAction, matMul, matTrans]
        constructor
        · rw [ha11, hb21, hx22]; ring
        · rw [ha22, hb12, hx11]; ring

/-! ### Part 4: Goursat's lemma for subdirect products -/

private theorem part4 (G₁ G₂ : Grp) (H : SubdirectProd G₁ G₂) :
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
  have h1_inv : G₁.inv G₁.one = G₁.one := by
    calc G₁.inv G₁.one = G₁.mul (G₁.inv G₁.one) G₁.one := (G₁.mul_one _).symm
      _ = G₁.one := G₁.inv_mul G₁.one
  have h2_inv : G₂.inv G₂.one = G₂.one := by
    calc G₂.inv G₂.one = G₂.mul (G₂.inv G₂.one) G₂.one := (G₂.mul_one _).symm
      _ = G₂.one := G₂.inv_mul G₂.one
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- N_1 is normal in G_1
    refine ⟨H.one_mem, ?_, ?_, ?_⟩
    · intro a b ha hb
      have h := H.mul_mem ha hb
      rwa [G₂.one_mul] at h
    · intro a ha
      have h := H.inv_mem ha
      rwa [h2_inv] at h
    · intro g n hn
      rcases H.surj_left g with ⟨y, hy⟩
      have h := H.mul_mem (H.mul_mem hy hn) (H.inv_mem hy)
      rwa [G₂.mul_one, G₂.mul_inv] at h
  · -- N_2 is normal in G_2
    refine ⟨H.one_mem, ?_, ?_, ?_⟩
    · intro a b ha hb
      have h := H.mul_mem ha hb
      rwa [G₁.one_mul] at h
    · intro a ha
      have h := H.inv_mem ha
      rwa [h1_inv] at h
    · intro g n hn
      rcases H.surj_right g with ⟨x, hx⟩
      have h := H.mul_mem (H.mul_mem hx hn) (H.inv_mem hx)
      rwa [G₁.mul_one, G₁.mul_inv] at h
  · -- Goursat coset equivalence
    intro g₁ g₁' g₂ g₂' h h'
    have hdiff : H.mem (G₁.mul (G₁.inv g₁) g₁') (G₂.mul (G₂.inv g₂) g₂') :=
      H.mul_mem (H.inv_mem h) h'
    constructor
    · intro hn1
      have h2 := H.mul_mem (H.inv_mem hn1) hdiff
      rwa [G₁.inv_mul, h2_inv, G₂.one_mul] at h2
    · intro hn2
      have h1 := H.mul_mem hdiff (H.inv_mem hn2)
      rwa [h1_inv, G₁.mul_one, G₂.mul_inv] at h1
  · -- Saturation of H by N_1 x N_2-cosets
    intro g₁ h₁ g₂ h₂ hg hn1 hn2
    have hmul := H.mul_mem (H.mul_mem hg hn1) hn2
    have hleft : G₁.mul (G₁.mul g₁ (G₁.mul (G₁.inv g₁) h₁)) G₁.one = h₁ := by
      rw [G₁.mul_one, ← G₁.mul_assoc, G₁.mul_inv, G₁.one_mul]
    have hright : G₂.mul (G₂.mul g₂ G₂.one) (G₂.mul (G₂.inv g₂) h₂) = h₂ := by
      rw [G₂.mul_one, ← G₂.mul_assoc, G₂.mul_inv, G₂.one_mul]
    rwa [hleft, hright] at hmul

private theorem main_proved : type_of% @OMA.S_mo_513914.main :=
  ⟨part1, part2, part3, part4⟩

end OMA.P_mo_513914

theorem OMA.solution : type_of% @OMA.S_mo_513914.main :=
  OMA.P_mo_513914.main_proved

import OMAStatements.S_mo_496929

namespace OMA.S_mo_496929

private lemma cx_ext {A : Type} {z w : Cx A} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z
  cases w
  congr

private lemma mat2_ext {A : Type} {X Y : Mat2Cx A}
    (h00 : X.m00 = Y.m00) (h01 : X.m01 = Y.m01) (h10 : X.m10 = Y.m10) (h11 : X.m11 = Y.m11) :
    X = Y := by
  cases X
  cases Y
  congr

private def cxSub {A : Type} [CommRing A] (z w : Cx A) : Cx A :=
  ⟨z.re - w.re, z.im - w.im⟩

private def mat2Tr {A : Type} [Add A] (X : Mat2Cx A) : Cx A :=
  cxAdd X.m00 X.m11

private def mat2Det {A : Type} [CommRing A] (X : Mat2Cx A) : Cx A :=
  cxSub (cxMul X.m00 X.m11) (cxMul X.m01 X.m10)

private lemma cxMul_comm {A : Type} [CommRing A] (z w : Cx A) : cxMul z w = cxMul w z := by
  apply cx_ext <;> dsimp only [cxMul] <;> ring

private lemma cxMul_assoc {A : Type} [CommRing A] (z w u : Cx A) :
    cxMul (cxMul z w) u = cxMul z (cxMul w u) := by
  apply cx_ext <;> dsimp only [cxMul] <;> ring

private lemma cxOne_mul {A : Type} [CommRing A] (z : Cx A) : cxMul ⟨1, 0⟩ z = z := by
  apply cx_ext <;> dsimp only [cxMul] <;> ring

private lemma mat2Mul_assoc {A : Type} [CommRing A] (X Y Z : Mat2Cx A) :
    mat2Mul (mat2Mul X Y) Z = mat2Mul X (mat2Mul Y Z) := by
  apply mat2_ext <;> apply cx_ext <;> dsimp only [mat2Mul, cxAdd, cxMul] <;> ring

private lemma mat2One_mul {A : Type} [CommRing A] (X : Mat2Cx A) :
    mat2Mul mat2One X = X := by
  apply mat2_ext <;> apply cx_ext <;> dsimp only [mat2Mul, mat2One, cxAdd, cxMul] <;> ring

private lemma mat2Tr_mul_comm {A : Type} [CommRing A] (X Y : Mat2Cx A) :
    mat2Tr (mat2Mul X Y) = mat2Tr (mat2Mul Y X) := by
  apply cx_ext <;> dsimp only [mat2Tr, mat2Mul, cxAdd, cxMul] <;> ring

private lemma mat2Det_mul {A : Type} [CommRing A] (X Y : Mat2Cx A) :
    mat2Det (mat2Mul X Y) = cxMul (mat2Det X) (mat2Det Y) := by
  apply cx_ext <;> dsimp only [mat2Det, mat2Mul, cxAdd, cxSub, cxMul] <;> ring

private lemma mat2Det_one {A : Type} [CommRing A] :
    mat2Det (mat2One (A := A)) = ⟨1, 0⟩ := by
  apply cx_ext <;> dsimp only [mat2Det, mat2One, cxSub, cxMul] <;> ring

private lemma mat2Det_skewHerm2 {A : Type} [CommRing A] (Ω : SkewHerm2 A) :
    mat2Det (skewHerm2ToMat Ω) = ⟨-(c2Form Ω), 0⟩ := by
  apply cx_ext <;> dsimp only [mat2Det, skewHerm2ToMat, cxSub, cxMul, c2Form] <;> ring

lemma chern_weil_identities (A : Type) [CommRing A] (Ω : SkewHerm2 A) :
    c2Form Ω = pfaffian4 (realifyU2 Ω) ∧
    2 * (c1Form Ω * c1Form Ω - 2 * c2Form Ω) = negTraceSq4 (realifyU2 Ω) := by
  constructor
  · unfold c2Form pfaffian4 realifyU2
    ring
  · unfold c1Form c2Form negTraceSq4 realifyU2
    ring

lemma chern_pontryagin_euler_field (K : Type) [Field K] (_h2 : (2 : K) ≠ 0) (Ω : SkewHerm2 K) :
    c1Form Ω * c1Form Ω = p1Form (realifyU2 Ω) + 2 * pfaffian4 (realifyU2 Ω) := by
  unfold c1Form p1Form pfaffian4 realifyU2
  ring

lemma u2_gauge_invariance (A : Type) [CommRing A] (U : Mat2Cx A) (Ω : SkewHerm2 A)
    (hU : IsUnitary2 U) :
    skewHerm2ToMat (conjU2 U Ω) = mat2Mul (mat2Mul U (skewHerm2ToMat Ω)) (mat2Adj U) ∧
    c1Form (conjU2 U Ω) = c1Form Ω ∧
    c2Form (conjU2 U Ω) = c2Form Ω ∧
    pfaffian4 (realifyU2 (conjU2 U Ω)) = pfaffian4 (realifyU2 Ω) ∧
    negTraceSq4 (realifyU2 (conjU2 U Ω)) = negTraceSq4 (realifyU2 Ω) := by
  set M := mat2Mul (mat2Mul U (skewHerm2ToMat Ω)) (mat2Adj U)
  have hskew : skewHerm2ToMat (conjU2 U Ω) = M := by
    apply mat2_ext <;> apply cx_ext <;>
      dsimp only [M, conjU2, skewHerm2ToMat, mat2Mul, mat2Adj, cxAdd, cxMul, cxConj] <;> ring
  have htr : mat2Tr M = mat2Tr (skewHerm2ToMat Ω) := by
    calc mat2Tr M
        = mat2Tr (mat2Mul (mat2Adj U) (mat2Mul U (skewHerm2ToMat Ω))) :=
          mat2Tr_mul_comm _ _
      _ = mat2Tr (mat2Mul (mat2Mul (mat2Adj U) U) (skewHerm2ToMat Ω)) := by
          rw [mat2Mul_assoc]
      _ = mat2Tr (mat2Mul mat2One (skewHerm2ToMat Ω)) := by
          rw [hU.1]
      _ = mat2Tr (skewHerm2ToMat Ω) := by
          rw [mat2One_mul]
  have hc1 : c1Form (conjU2 U Ω) = c1Form Ω := by
    have him := congrArg Cx.im htr
    dsimp only [mat2Tr, cxAdd, skewHerm2ToMat] at him
    unfold c1Form conjU2
    dsimp only
    rw [← him]
  have hdet : mat2Det M = mat2Det (skewHerm2ToMat Ω) := by
    calc mat2Det M
        = cxMul (cxMul (mat2Det U) (mat2Det (skewHerm2ToMat Ω))) (mat2Det (mat2Adj U)) := by
          dsimp only [M]
          rw [mat2Det_mul, mat2Det_mul]
      _ = cxMul (cxMul (mat2Det U) (mat2Det (mat2Adj U))) (mat2Det (skewHerm2ToMat Ω)) := by
          rw [cxMul_assoc, cxMul_comm (mat2Det (skewHerm2ToMat Ω)), ← cxMul_assoc]
      _ = cxMul (mat2Det (mat2Mul U (mat2Adj U))) (mat2Det (skewHerm2ToMat Ω)) := by
          rw [← mat2Det_mul]
      _ = cxMul (mat2Det mat2One) (mat2Det (skewHerm2ToMat Ω)) := by
          rw [hU.2]
      _ = mat2Det (skewHerm2ToMat Ω) := by
          rw [mat2Det_one, cxOne_mul]
  have hc2 : c2Form (conjU2 U Ω) = c2Form Ω := by
    rw [← hskew, mat2Det_skewHerm2, mat2Det_skewHerm2] at hdet
    have hre := congrArg Cx.re hdet
    dsimp only at hre
    exact neg_inj.mp hre
  have hpf : pfaffian4 (realifyU2 (conjU2 U Ω)) = pfaffian4 (realifyU2 Ω) := by
    rw [← (chern_weil_identities A (conjU2 U Ω)).1, ← (chern_weil_identities A Ω).1, hc2]
  have htrsq : negTraceSq4 (realifyU2 (conjU2 U Ω)) = negTraceSq4 (realifyU2 Ω) := by
    rw [← (chern_weil_identities A (conjU2 U Ω)).2, ← (chern_weil_identities A Ω).2, hc1, hc2]
  exact ⟨hskew, hc1, hc2, hpf, htrsq⟩

lemma aps_boundary_obstruction :
    (∀ (σ χ : ℤ) (η : ℚ), η = -η → apsC1Sq σ χ η = ((3 * σ + 2 * χ : ℤ) : ℚ)) ∧
    (∀ (σ₁ σ₂ χ₁ χ₂ : ℤ) (η₁ η₂ : ℚ), η₁ + η₂ = 0 →
      apsC1Sq σ₁ χ₁ η₁ + apsC1Sq σ₂ χ₂ η₂ = ((3 * (σ₁ + σ₂) + 2 * (χ₁ + χ₂) : ℤ) : ℚ)) ∧
    (∀ (σ χ n : ℤ), apsC1Sq σ χ (-2 / 9 : ℚ) ≠ (n : ℚ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ χ η hη
    have h2η : (2 : ℚ) * η = 0 := by
      calc (2 : ℚ) * η = η + η := by ring
        _ = η + (-η) := by nth_rw 2 [hη]
        _ = 0 := add_neg_cancel η
    have hη0 : η = 0 := (mul_eq_zero.mp h2η).resolve_left (OfNat.ofNat_ne_zero 2)
    unfold apsC1Sq
    rw [hη0]
    push_cast
    ring
  · intro σ₁ σ₂ χ₁ χ₂ η₁ η₂ hη
    unfold apsC1Sq
    push_cast
    calc 3 * (σ₁ : ℚ) + 2 * (χ₁ : ℚ) + 3 * η₁ + (3 * (σ₂ : ℚ) + 2 * (χ₂ : ℚ) + 3 * η₂)
        = 3 * ((σ₁ : ℚ) + (σ₂ : ℚ)) + 2 * ((χ₁ : ℚ) + (χ₂ : ℚ)) + 3 * (η₁ + η₂) := by ring
      _ = 3 * ((σ₁ : ℚ) + (σ₂ : ℚ)) + 2 * ((χ₁ : ℚ) + (χ₂ : ℚ)) + 3 * 0 := by rw [hη]
      _ = 3 * ((σ₁ : ℚ) + (σ₂ : ℚ)) + 2 * ((χ₁ : ℚ) + (χ₂ : ℚ)) := by ring
  · intro σ χ n hEq
    unfold apsC1Sq at hEq
    have hcast : ((3 * (3 * σ + 2 * χ - n) : ℤ) : ℚ) = ((2 : ℤ) : ℚ) := by
      have hmul : 3 * (3 * (σ : ℚ) + 2 * (χ : ℚ) + 3 * (-2 / 9 : ℚ)) = 3 * (n : ℚ) :=
        congrArg (fun x : ℚ => 3 * x) hEq
      have h9 : 3 * (3 * (-2 / 9 : ℚ)) = -2 := by
        have h3 : (9 : ℚ) * (-2 / 9 : ℚ) = -2 := mul_div_cancel₀ (-2 : ℚ) (OfNat.ofNat_ne_zero 9)
        calc 3 * (3 * (-2 / 9 : ℚ)) = (9 : ℚ) * (-2 / 9 : ℚ) := by ring
          _ = -2 := h3
      push_cast
      calc 3 * (3 * (σ : ℚ) + 2 * (χ : ℚ) - (n : ℚ))
          = 3 * (3 * (σ : ℚ) + 2 * (χ : ℚ) + 3 * (-2 / 9 : ℚ)) - 3 * (n : ℚ) -
              3 * (3 * (-2 / 9 : ℚ)) := by ring
        _ = 3 * (n : ℚ) - 3 * (n : ℚ) - (-2) := by rw [hmul, h9]
        _ = 2 := by ring
    have hint : (3 * (3 * σ + 2 * χ - n) : ℤ) = 2 := Int.cast_injective hcast
    omega

end OMA.S_mo_496929

theorem OMA.solution : type_of% @OMA.S_mo_496929.main :=
  ⟨OMA.S_mo_496929.chern_weil_identities,
   OMA.S_mo_496929.chern_pontryagin_euler_field,
   OMA.S_mo_496929.u2_gauge_invariance,
   OMA.S_mo_496929.aps_boundary_obstruction⟩

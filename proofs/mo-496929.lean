import OMAStatements.S_mo_496929
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

open OMA.S_mo_496929

namespace OMA.P_mo_496929

variable {A : Type} [CommRing A]

lemma cxEq {x y : Cx A} (hr : x.re = y.re) (hi : x.im = y.im) : x = y := by
  cases x
  cases y
  cases hr
  cases hi
  rfl

lemma matEq {X Y : Mat2Cx A} (h00 : X.m00 = Y.m00) (h01 : X.m01 = Y.m01)
    (h10 : X.m10 = Y.m10) (h11 : X.m11 = Y.m11) : X = Y := by
  cases X
  cases Y
  cases h00
  cases h01
  cases h10
  cases h11
  rfl

def det (X : Mat2Cx A) : Cx A :=
  let p := cxMul X.m00 X.m11
  let q := cxMul X.m01 X.m10
  ⟨p.re - q.re, p.im - q.im⟩

def tr (X : Mat2Cx A) : Cx A := cxAdd X.m00 X.m11

lemma detMul (X Y : Mat2Cx A) : det (mat2Mul X Y) = cxMul (det X) (det Y) := by
  apply cxEq <;> simp only [det, mat2Mul, cxAdd, cxMul] <;> ring

lemma mulAssoc (X Y Z : Mat2Cx A) :
    mat2Mul (mat2Mul X Y) Z = mat2Mul X (mat2Mul Y Z) := by
  apply matEq <;> apply cxEq <;> simp only [mat2Mul, cxAdd, cxMul] <;> ring

lemma mulOne (X : Mat2Cx A) : mat2Mul X mat2One = X := by
  apply matEq <;> apply cxEq <;> simp only [mat2Mul, mat2One, cxAdd, cxMul] <;> ring

lemma trCyclic (X Y : Mat2Cx A) : tr (mat2Mul X Y) = tr (mat2Mul Y X) := by
  apply cxEq <;> simp only [tr, mat2Mul, cxAdd, cxMul] <;> ring

lemma reconstruct (U : Mat2Cx A) (Ω : SkewHerm2 A) :
    skewHerm2ToMat (conjU2 U Ω) = mat2Mul (mat2Mul U (skewHerm2ToMat Ω)) (mat2Adj U) := by
  apply matEq <;> apply cxEq <;>
    simp only [skewHerm2ToMat, conjU2, mat2Mul, mat2Adj, cxAdd, cxMul, cxConj] <;> ring

lemma pointwise (Ω : SkewHerm2 A) :
    c2Form Ω = pfaffian4 (realifyU2 Ω) ∧
    2 * (c1Form Ω * c1Form Ω - 2 * c2Form Ω) = negTraceSq4 (realifyU2 Ω) := by
  constructor <;> simp only [c1Form, c2Form, pfaffian4, negTraceSq4, realifyU2] <;> ring

lemma gauge (U : Mat2Cx A) (Ω : SkewHerm2 A) (h : IsUnitary2 U) :
    skewHerm2ToMat (conjU2 U Ω) = mat2Mul (mat2Mul U (skewHerm2ToMat Ω)) (mat2Adj U) ∧
    c1Form (conjU2 U Ω) = c1Form Ω ∧
    c2Form (conjU2 U Ω) = c2Form Ω ∧
    pfaffian4 (realifyU2 (conjU2 U Ω)) = pfaffian4 (realifyU2 Ω) ∧
    negTraceSq4 (realifyU2 (conjU2 U Ω)) = negTraceSq4 (realifyU2 Ω) := by
  have ht : tr (skewHerm2ToMat (conjU2 U Ω)) = tr (skewHerm2ToMat Ω) := by
    rw [reconstruct, trCyclic (mat2Mul U (skewHerm2ToMat Ω)), ← mulAssoc, h.1]
    congr 1
    apply matEq <;> apply cxEq <;>
      simp only [mat2Mul, mat2One, cxAdd, cxMul] <;> ring
  have hd : det (skewHerm2ToMat (conjU2 U Ω)) = det (skewHerm2ToMat Ω) := by
    have hu := congrArg det h.1
    rw [detMul] at hu
    rw [reconstruct, detMul, detMul]
    let x := det U
    let y := det (mat2Adj U)
    let z := det (skewHerm2ToMat Ω)
    change cxMul (cxMul x z) y = z
    calc
      cxMul (cxMul x z) y = cxMul (cxMul y x) z := by
        apply cxEq <;> simp only [cxMul] <;> ring
      _ = cxMul (det (mat2One : Mat2Cx A)) z := by rw [show cxMul y x = _ from hu]
      _ = z := by apply cxEq <;> simp only [det, mat2One, cxMul] <;> ring
  have hc1 : c1Form (conjU2 U Ω) = c1Form Ω := by
    have him := congrArg Cx.im ht
    exact congrArg Neg.neg him
  have hc2 : c2Form (conjU2 U Ω) = c2Form Ω := by
    have hre := congrArg Cx.re hd
    change (0 * 0 - (conjU2 U Ω).a * (conjU2 U Ω).b) -
        ((conjU2 U Ω).c * -(conjU2 U Ω).c - (conjU2 U Ω).d * (conjU2 U Ω).d) =
      (0 * 0 - Ω.a * Ω.b) - (Ω.c * -Ω.c - Ω.d * Ω.d) at hre
    unfold c2Form
    linear_combination -hre
  refine ⟨reconstruct U Ω, hc1, hc2, ?_, ?_⟩
  · rw [← (pointwise _).1, ← (pointwise Ω).1, hc2]
  · rw [← (pointwise _).2, ← (pointwise Ω).2, hc1, hc2]

end OMA.P_mo_496929

open OMA.P_mo_496929

theorem OMA.solution : type_of% @OMA.S_mo_496929.main := by
  refine ⟨fun _ _ Ω => pointwise Ω, ?_, fun _ _ U Ω h => gauge U Ω h, ?_, ?_, ?_⟩
  · intro K _ _ Ω
    simp only [c1Form, p1Form, pfaffian4, realifyU2]
    ring
  · intro σ χ η hη
    unfold apsC1Sq
    push_cast
    linear_combination (3 / 2 : ℚ) * hη
  · intro σ₁ σ₂ χ₁ χ₂ η₁ η₂ hη
    unfold apsC1Sq
    push_cast
    linear_combination 3 * hη
  · intro σ χ n h
    unfold apsC1Sq at h
    have hr : 9 * (σ : ℚ) + 6 * (χ : ℚ) - 3 * (n : ℚ) = 2 := by
      linear_combination 3 * h
    have hi : 9 * σ + 6 * χ - 3 * n = 2 := by exact_mod_cast hr
    omega

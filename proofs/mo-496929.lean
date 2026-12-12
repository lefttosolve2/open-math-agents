import OMAStatements.S_mo_496929
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_496929

theorem part1 (A : Type) [CommRing A] (Ω : SkewHerm2 A) :
    c2Form Ω = pfaffian4 (realifyU2 Ω) ∧
      2 * (c1Form Ω * c1Form Ω - 2 * c2Form Ω) = negTraceSq4 (realifyU2 Ω) := by
  obtain ⟨a, b, c, d⟩ := Ω
  simp only [c2Form, pfaffian4, realifyU2, c1Form, negTraceSq4]
  constructor <;> ring

theorem part2 (K : Type) [Field K] (Ω : SkewHerm2 K) :
    c1Form Ω * c1Form Ω = p1Form (realifyU2 Ω) + 2 * pfaffian4 (realifyU2 Ω) := by
  obtain ⟨a, b, c, d⟩ := Ω
  simp only [p1Form, pfaffian4, realifyU2, c1Form]
  ring

theorem part3 (A : Type) [CommRing A] (U : Mat2Cx A) (Ω : SkewHerm2 A)
    (hU : IsUnitary2 U) :
      skewHerm2ToMat (conjU2 U Ω) = mat2Mul (mat2Mul U (skewHerm2ToMat Ω)) (mat2Adj U) ∧
      c1Form (conjU2 U Ω) = c1Form Ω ∧
      c2Form (conjU2 U Ω) = c2Form Ω ∧
      pfaffian4 (realifyU2 (conjU2 U Ω)) = pfaffian4 (realifyU2 Ω) ∧
      negTraceSq4 (realifyU2 (conjU2 U Ω)) = negTraceSq4 (realifyU2 Ω) := by
  obtain ⟨⟨p1, p2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩, ⟨s1, s2⟩⟩ := U
  obtain ⟨a, b, c, d⟩ := Ω
  obtain ⟨h, -⟩ := hU
  simp only [mat2Mul, mat2Adj, mat2One, cxAdd, cxMul, cxConj, Mat2Cx.mk.injEq,
    Cx.mk.injEq] at h
  obtain ⟨⟨h00, -⟩, ⟨h01r, h01i⟩, -, ⟨h11, -⟩⟩ := h
  have hc1 : c1Form (conjU2 ⟨⟨p1, p2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩, ⟨s1, s2⟩⟩ ⟨a, b, c, d⟩) =
      c1Form (⟨a, b, c, d⟩ : SkewHerm2 A) := by
    simp only [c1Form, conjU2, mat2Mul, mat2Adj, skewHerm2ToMat, cxAdd, cxMul, cxConj]
    linear_combination (-a) * h00 + (-b) * h11 + (-2 * d) * h01r + (2 * c) * h01i
  have hc2 : c2Form (conjU2 ⟨⟨p1, p2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩, ⟨s1, s2⟩⟩ ⟨a, b, c, d⟩) =
      c2Form (⟨a, b, c, d⟩ : SkewHerm2 A) := by
    simp only [c2Form, conjU2, mat2Mul, mat2Adj, skewHerm2ToMat, cxAdd, cxMul, cxConj]
    linear_combination (a * b - c * c - d * d) *
      ((q1 * q1 + q2 * q2 + s1 * s1 + s2 * s2) * h00 + h11
        - (p1 * q1 + p2 * q2 + r1 * s1 + r2 * s2) * h01r
        - (p1 * q2 - p2 * q1 + r1 * s2 - r2 * s1) * h01i)
  refine ⟨?_, hc1, hc2, ?_, ?_⟩
  · simp only [skewHerm2ToMat, conjU2, mat2Mul, mat2Adj, cxAdd, cxMul, cxConj,
      Mat2Cx.mk.injEq, Cx.mk.injEq]
    refine ⟨⟨?_, trivial⟩, trivial, ⟨?_, ?_⟩, ?_, trivial⟩ <;> ring
  · rw [← (part1 A _).1, ← (part1 A _).1, hc2]
  · rw [← (part1 A _).2, ← (part1 A _).2, hc2, hc1]

theorem part4 : (∀ (σ χ : ℤ) (η : ℚ), η = -η → apsC1Sq σ χ η = ((3 * σ + 2 * χ : ℤ) : ℚ)) ∧
     (∀ (σ₁ σ₂ χ₁ χ₂ : ℤ) (η₁ η₂ : ℚ), η₁ + η₂ = 0 →
       apsC1Sq σ₁ χ₁ η₁ + apsC1Sq σ₂ χ₂ η₂ = ((3 * (σ₁ + σ₂) + 2 * (χ₁ + χ₂) : ℤ) : ℚ)) ∧
     (∀ (σ χ n : ℤ), apsC1Sq σ χ (-2 / 9 : ℚ) ≠ (n : ℚ)) := by
  refine ⟨fun σ χ η h => ?_, fun σ₁ σ₂ χ₁ χ₂ η₁ η₂ h => ?_, fun σ χ n h => ?_⟩
  · have : η = 0 := by linarith
    subst this; simp [apsC1Sq]
  · simp only [apsC1Sq]; push_cast; linear_combination 3 * h
  · simp only [apsC1Sq] at h
    have h2 : ((9 * σ + 6 * χ - 3 * n : ℤ) : ℚ) = 2 := by push_cast; linear_combination 3 * h
    have h3 : (9 * σ + 6 * χ - 3 * n : ℤ) = 2 := by exact_mod_cast h2
    omega

end OMA.S_mo_496929

theorem OMA.solution : type_of% @OMA.S_mo_496929.main :=
  ⟨fun A _ Ω => OMA.S_mo_496929.part1 A Ω, fun K _ _ Ω => OMA.S_mo_496929.part2 K Ω,
    fun A _ U Ω hU => OMA.S_mo_496929.part3 A U Ω hU, OMA.S_mo_496929.part4⟩

import OMAStatements.S_mo_503625
import Mathlib
open OMA.S_mo_503625 in
/-- Unfold the frame, contact-form and chart definitions; each part is an integer ring identity. -/
theorem OMA.solution : type_of% @OMA.S_mo_503625.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro x ⟨a, b, c⟩
    simp only [stdToFrame, frameToStd, add3, smul3, X1, X2, X3, Vec3.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  · rintro x ⟨a, b, c⟩
    simp only [stdToFrame, frameToStd, add3, smul3, X1, X2, X3, Vec3.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  · intro x; simp [alphaForm, X1, X2, X3]
  · intro x f g df2 dg1; simp only [alphaForm, heisBracket, add3, smul3, X1, X2, X3]; ring
  · intro x f g df2 dg1 hf hg h
    have h1 : alphaForm x (heisBracket x f g df2 dg1) = f * g := by
      simp only [alphaForm, heisBracket, add3, smul3, X1, X2, X3]; ring
    rw [h] at h1
    simp only [alphaForm] at h1
    exact mul_ne_zero hf hg (by linarith)
  · intro x y z; simp only [prodChart, prodChartInv, Prod.mk.injEq]; refine ⟨trivial, trivial, by ring⟩
  · intro u v w; simp only [prodChart, prodChartInv, Prod.mk.injEq]; refine ⟨trivial, trivial, by ring⟩
  · intro u v w; simp [dProdChartInv, X1, Y2, X3, prodChartInv]

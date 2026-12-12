import OMAStatements.S_mo_503625
import Mathlib.Tactic.Ring

open OMA.S_mo_503625

namespace OMA.P_mo_503625

theorem bracketAlpha (x f g df2 dg1 : Int) :
    alphaForm x (heisBracket x f g df2 dg1) = f * g := by
  simp [alphaForm, heisBracket, add3, smul3, X1, X2, X3]
  <;> ring

end OMA.P_mo_503625

theorem OMA.solution : type_of% @OMA.S_mo_503625.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, OMA.P_mo_503625.bracketAlpha, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rintro x ⟨a, b, c⟩
    simp [stdToFrame, frameToStd, add3, smul3, X1, X2, X3, Vec3.mk.injEq]
    <;> ring
  · rintro x ⟨a, b, c⟩
    simp [stdToFrame, frameToStd, add3, smul3, X1, X2, X3, Vec3.mk.injEq]
    <;> ring
  · intro x
    simp [alphaForm, X1, X2, X3]
  · intro x f g df2 dg1 hf hg h
    have hz := OMA.P_mo_503625.bracketAlpha x f g df2 dg1
    rw [h] at hz
    exact (mul_ne_zero hf hg) (by simpa [alphaForm] using hz.symm)
  · intro x y z
    simp [prodChart, prodChartInv]
  · intro u v w
    simp [prodChart, prodChartInv]
  · intro u v w
    exact ⟨rfl, rfl, rfl⟩

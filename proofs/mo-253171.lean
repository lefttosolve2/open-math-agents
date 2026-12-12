import OMAStatements.S_mo_253171
import Mathlib
open OMA.S_mo_253171 in
/-- Unfold the incidence and cup-product definitions; everything is linear/polynomial integer arithmetic. -/
theorem OMA.solution : type_of% @OMA.S_mo_253171.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s t y1 y2; simp only [onFlag, triv1]; ring
  · intro s t y
    obtain ⟨a, b, c⟩ := y
    simp only [onFlag, triv1, Prod.mk.injEq, Pt3.mk.injEq, true_and, and_true]
    constructor <;> intro h <;> linarith
  · intro u v x1 x2; simp only [onFlag, triv2]; ring
  · intro u v x
    obtain ⟨a, b, c⟩ := x
    simp only [onFlag, triv2, Prod.mk.injEq, Pt3.mk.injEq, true_and, and_true]
    constructor <;> intro h <;> linarith
  · simp [cup3, classA, classB]
  · intro p q h1 h2; simp [cup3, classA, classB] at h1 h2; exact ⟨h2, h1⟩
  · intro u; simp only [cup3, classA, classB]; constructor <;> ring
  · intro u
    obtain ⟨p, q⟩ := u
    simp only [cup3, classA, classB]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : q * (2 * p + q) = 0 := by linarith
      have h2' : p * (p + 2 * q) = 0 := by linarith
      rcases mul_eq_zero.mp h1' with hq | hq
      · subst hq
        have : p * p = 0 := by linarith
        exact ⟨mul_self_eq_zero.mp this, rfl⟩
      · have hq2 : q = -2 * p := by linarith
        subst hq2
        have : p * p = 0 := by nlinarith
        have hp := mul_self_eq_zero.mp this
        subst hp; simp
    · rintro ⟨rfl, rfl⟩; simp

import OMAStatements.S_mo_204215
import Mathlib

open OMA.S_mo_204215

theorem OMA.hoch204215_two (A : Type) [CommRing A] (φ : A → A → A → ℂ)
    (h : ∀ a0 a1 a2 a3 : A, hoch2 φ a0 a1 a2 a3 = 0) (a0 a1 a2 a3 : A) :
    hoch2 (anti2 φ) a0 a1 a2 a3 = 0 := by
  unfold hoch2 at h
  unfold hoch2 anti2
  linear_combination (norm := ring_nf) (1 / 2 : ℂ) * (2 * h a0 a1 a2 a3 - h a0 a1 a3 a2
    - h a0 a2 a1 a3 + h a0 a2 a3 a1 + h a0 a3 a1 a2)

theorem OMA.hoch204215_three (A : Type) [CommRing A] (φ : A → A → A → A → ℂ)
    (h : ∀ a0 a1 a2 a3 a4 : A, hoch3 φ a0 a1 a2 a3 a4 = 0) (a0 a1 a2 a3 a4 : A) :
    hoch3 (anti3 φ) a0 a1 a2 a3 a4 = 0 := by
  unfold hoch3 at h
  unfold hoch3 anti3
  linear_combination (norm := ring_nf) (1 / 6 : ℂ) * (3 * h a0 a1 a2 a3 a4 - 2 * h a0 a1 a2 a4 a3
    - 2 * h a0 a1 a3 a2 a4 + 2 * h a0 a1 a3 a4 a2 + 2 * h a0 a1 a4 a2 a3 - h a0 a1 a4 a3 a2
    - 2 * h a0 a2 a1 a3 a4 + h a0 a2 a1 a4 a3 + 2 * h a0 a2 a3 a1 a4 - 2 * h a0 a2 a3 a4 a1
    - h a0 a2 a4 a1 a3 + h a0 a2 a4 a3 a1 + 2 * h a0 a3 a1 a2 a4 - 2 * h a0 a3 a1 a4 a2
    - h a0 a3 a2 a1 a4 + h a0 a3 a2 a4 a1 + 2 * h a0 a3 a4 a1 a2 - h a0 a3 a4 a2 a1
    - 2 * h a0 a4 a1 a2 a3 + h a0 a4 a1 a3 a2 + h a0 a4 a2 a1 a3 - h a0 a4 a2 a3 a1
    - h a0 a4 a3 a1 a2)

theorem OMA.solution : type_of% @OMA.S_mo_204215.main := by
  refine ⟨?_, ?_⟩
  · intro A _ _ φ h a0 a1 a2 a3
    exact OMA.hoch204215_two A φ h a0 a1 a2 a3
  · intro A _ _ φ h a0 a1 a2 a3 a4
    exact OMA.hoch204215_three A φ h a0 a1 a2 a3 a4

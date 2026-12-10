import OMAStatements.S_mo_250798
import Mathlib

theorem Y250798par {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (u v : F) :
    ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 - ‖u - v‖ ^ 2 / 4 := by
  have h := parallelogram_law_with_norm ℝ u v
  rw [norm_smul, mul_pow]
  norm_num
  nlinarith [h]

theorem OMA.solution : type_of% @OMA.S_mo_250798.main := by
  intro E F G H _ _ _ _ _ _ _ _ A J D b α x y hα hx hy
  have h1 := hx y
  have h2 := hy x
  unfold OMA.S_mo_250798.l2Loss at h1 h2
  have hD : ‖D y‖ ^ 2 ≤ ‖D x‖ ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hD
  · have hm := hx ((1 / 2 : ℝ) • (x + y))
    unfold OMA.S_mo_250798.l2Loss at hm
    have e1 : A ((1 / 2 : ℝ) • (x + y)) - b = (1 / 2 : ℝ) • ((A x - b) + (A y - b)) := by
      rw [map_smul, map_add]
      module
    have e2 : J ((1 / 2 : ℝ) • (x + y)) = (1 / 2 : ℝ) • (J x + J y) := by
      rw [map_smul, map_add]
    rw [e1, e2, Y250798par, Y250798par] at hm
    have e3 : A x - b - (A y - b) = A (x - y) := by rw [map_sub]; abel
    have e4 : J x - J y = J (x - y) := by rw [map_sub]
    rw [e3, e4] at hm
    nlinarith

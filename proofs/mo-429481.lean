import OMAStatements.S_mo_429481
import Mathlib

namespace OMA.P_j5_429481

open OMA.S_mo_429481 Matrix

theorem key_ex (x : Fin 3 → ℝ) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (w : Fin 6 → ℝ)
    (h1 : x 0 * w 0 + x 1 * w 1 + x 2 * w 2 = 0) (h2 : x 0 * w 3 + x 1 * w 4 + x 2 * w 5 = 0) :
    ∀ i, ∑ j, frame x i j * (∑ k, frame x k j * w k) = (1 + x 2 ^ 2) * w i := by
  intro i
  fin_cases i <;> simp [frame, Fin.sum_univ_succ]
  · linear_combination (-(1 + x 2 ^ 2) * x 0) * h1 +
      (x 0 ^ 2 * w 0 + x 0 * x 1 * w 1 + x 0 * x 2 * w 2 - w 4) * hx
  · linear_combination (-(1 + x 2 ^ 2) * x 1) * h1 +
      (x 0 * x 1 * w 0 + x 1 ^ 2 * w 1 + x 1 * x 2 * w 2 + w 3) * hx
  · linear_combination (-(1 + x 2 ^ 2) * x 2) * h1 +
      (x 0 * x 2 * w 0 + x 1 * x 2 * w 1 + x 2 ^ 2 * w 2 + w 2) * hx
  · linear_combination (-(1 + x 2 ^ 2) * x 0) * h2 +
      (x 0 ^ 2 * w 3 + x 0 * x 1 * w 4 + x 0 * x 2 * w 5 + w 1) * hx
  · linear_combination (-(1 + x 2 ^ 2) * x 1) * h2 +
      (x 0 * x 1 * w 3 + x 1 ^ 2 * w 4 + x 1 * x 2 * w 5 - w 0) * hx
  · linear_combination (-(1 + x 2 ^ 2) * x 2) * h2 +
      (x 0 * x 2 * w 3 + x 1 * x 2 * w 4 + x 2 ^ 2 * w 5 + w 5) * hx

theorem key_un (x : Fin 3 → ℝ) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (y : Fin 4 → ℝ) :
    ∀ j, ∑ k, frame x k j * (∑ l, frame x k l * y l) = (1 + x 2 ^ 2) * y j := by
  intro j
  fin_cases j <;> simp [frame, Fin.sum_univ_succ]
  · linear_combination ((x 0 ^ 2 + x 1 ^ 2 - 1) * y 0) * hx
  · linear_combination ((x 0 ^ 2 + x 1 ^ 2 - 1) * y 1) * hx
  · linear_combination (y 2) * hx
  · linear_combination (y 3) * hx

theorem tang (x : Fin 3 → ℝ) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (v : Fin 4 → ℝ) :
    tangentPair x (frame x *ᵥ v) := by
  constructor
  · simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    linear_combination (-x 0 * v 0 + x 1 * v 1) * hx
  · simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    linear_combination (-x 1 * v 0 - x 0 * v 1) * hx

end OMA.P_j5_429481

open OMA.S_mo_429481 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_429481.main := by
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [frame] <;> fun_prop
  · intro x hx
    refine ⟨OMA.P_j5_429481.tang x hx, ?_⟩
    intro w hw
    have hs : (1 + x 2 ^ 2) ≠ 0 := by positivity
    refine ⟨fun j => (1 + x 2 ^ 2)⁻¹ * ∑ k, frame x k j * w k, ?_, ?_⟩
    · funext i
      have := OMA.P_j5_429481.key_ex x hx w hw.1 hw.2 i
      simp only [Matrix.mulVec, dotProduct]
      calc ∑ j, frame x i j * ((1 + x 2 ^ 2)⁻¹ * ∑ k, frame x k j * w k)
          = (1 + x 2 ^ 2)⁻¹ * ∑ j, frame x i j * (∑ k, frame x k j * w k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = w i := by rw [this]; field_simp
    · intro y hy
      funext j
      have := OMA.P_j5_429481.key_un x hx y j
      rw [← hy]
      simp only [Matrix.mulVec, dotProduct] at this ⊢
      rw [this]; field_simp

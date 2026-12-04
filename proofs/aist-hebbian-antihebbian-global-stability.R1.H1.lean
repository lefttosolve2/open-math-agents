import OMAReductions.R_aist_hebbian_antihebbian_global_stability_R1
import Mathlib

-- Step aist-hebbian-antihebbian-global-stability.R1.H1: equilibrium orthonormality
-- Credit: @wqty123

open Matrix
open OMA.S_aist_hebbian_antihebbian_global_stability

theorem OMA.solution : OMA.R_aist_hebbian_antihebbian_global_stability_R1.H1 := by
  intro k n τ A W M hτ hM hWr hMr
  have hwz : M⁻¹ * W * A - W = 0 := by
    exact (by simpa [rhsW] using hWr)
  have hW : M⁻¹ * W * A = W := sub_eq_zero.mp hwz
  have hmz : M⁻¹ * W * A * Wᵀ * M⁻¹ - M = 0 := by
    exact (by simpa [rhsM, hτ] using hMr)
  have hEq : M⁻¹ * W * A * Wᵀ * M⁻¹ = M := sub_eq_zero.mp hmz
  rw [hW] at hEq
  have hs : Mᵀ = M := by
    have h := hM.isHermitian.eq
    simpa using h
  have hsi : (M⁻¹)ᵀ = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hs]
  calc
    (M⁻¹ * W) * (M⁻¹ * W)ᵀ
        = M⁻¹ * W * Wᵀ * M⁻¹ := by
          rw [Matrix.transpose_mul, hsi]
          repeat rw [← Matrix.mul_assoc]
    _ = M⁻¹ * (W * Wᵀ * M⁻¹) := by
          repeat rw [Matrix.mul_assoc]
    _ = M⁻¹ * M := by rw [hEq]
    _ = 1 := by
          exact Matrix.nonsing_inv_mul M (by
            rw [← Matrix.isUnit_iff_isUnit_det]
            exact hM.isUnit)

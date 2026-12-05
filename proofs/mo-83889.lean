import OMAStatements.S_mo_83889
import Mathlib
open OMA.S_mo_83889
namespace OMAAux_S_mo_83889

theorem main_aux : ¬ (∀ x z : ℝ, |z| < 1 →
      HasSum (fun n => L n x * z ^ n) ((z - 1)⁻¹ * Real.exp (-(x * z) / (z - 1)))) := by
  intro h
  have h1 := h 0 0 (by norm_num)
  have h2 : HasSum (fun n => L n 0 * (0:ℝ) ^ n) 1 := by
    have h3 : L 0 0 * (0:ℝ) ^ 0 = 1 := by simp [L]
    have := hasSum_single (f := fun n => L n 0 * (0:ℝ) ^ n) 0 (fun n hn => by rw [zero_pow hn, mul_zero])
    rwa [h3] at this
  have h4 := h1.unique h2
  norm_num at h4
end OMAAux_S_mo_83889

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83889.main) := by exact @OMAAux_S_mo_83889.main_aux

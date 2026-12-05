import OMAStatements.S_mo_450199
import Mathlib
open OMA.S_mo_450199
namespace OMAAux_S_mo_450199

theorem main_aux : ¬ (∀ μ ν s₁ s₂ : ℝ, 0 < μ → 0 ≤ ν → s₁ < s₂ → ∀ s ∈ Set.Icc s₁ s₂,
      μ ≤ -deriv (deriv (v μ ν s₁ s₂)) s - μ * v μ ν s₁ s₂ s) := by
  intro h
  have h1 := h 1 0 0 2 one_pos le_rfl two_pos 1 ⟨by norm_num, by norm_num⟩
  have hv : v 1 0 0 2 = fun s => 1/2 * (1 - (s-1)^2) := by
    funext s
    unfold v
    norm_num
  have hd : deriv (v 1 0 0 2) = fun s => -(s-1) := by
    funext s
    rw [hv]
    have : HasDerivAt (fun s : ℝ => 1/2 * (1 - (s-1)^2)) (-(s-1)) s := by
      refine (((((hasDerivAt_id s).sub_const 1).pow 2).const_sub 1).const_mul (1/2 : ℝ)).congr_deriv ?_
      simp
      try ring
    exact this.deriv
  have hdd : deriv (deriv (v 1 0 0 2)) 1 = -1 := by
    rw [hd]
    exact (((hasDerivAt_id (1:ℝ)).sub_const 1).neg).deriv
  rw [hdd, hv] at h1
  norm_num at h1
end OMAAux_S_mo_450199

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450199.main) := by exact @OMAAux_S_mo_450199.main_aux

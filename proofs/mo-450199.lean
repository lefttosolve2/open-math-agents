import OMAStatements.S_mo_450199
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450199.main) := by
  intro h
  have h1 := h 1 0 0 2 (by norm_num) (by norm_num) (by norm_num) 1 ⟨by norm_num, by norm_num⟩
  have hv : OMA.S_mo_450199.v 1 0 0 2 = fun t : ℝ => t - t ^ 2 / 2 := by
    funext t
    unfold OMA.S_mo_450199.v
    ring
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - t) t := by
    intro t
    have h2 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2)
        (1 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1 / 2) t :=
      (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2)
    refine h2.congr_deriv ?_
    norm_num
  have hd1 : deriv (fun t : ℝ => t - t ^ 2 / 2) = fun t : ℝ => 1 - t := by
    funext t
    exact (hd t).deriv
  have hd2 : deriv (fun t : ℝ => 1 - t) 1 = -1 := by
    have h3 : HasDerivAt (fun t : ℝ => 1 - t) (-1) (1 : ℝ) :=
      (hasDerivAt_id' (1 : ℝ)).const_sub 1
    exact h3.deriv
  rw [hv, hd1, hd2] at h1
  norm_num at h1

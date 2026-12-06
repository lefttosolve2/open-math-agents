import OMAStatements.S_mo_450199
import Mathlib

open OMA.S_mo_450199 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450199.main) := by
  intro h
  have hv : v 1 0 0 2 = fun s : ℝ => s - s ^ 2 / 2 := by
    funext s; unfold v; ring
  have h2 : deriv (v 1 0 0 2) = fun s : ℝ => 1 - s := by
    rw [hv]; funext s
    have hd1 : DifferentiableAt ℝ (fun s : ℝ => s) s := by fun_prop
    have hd2 : DifferentiableAt ℝ (fun s : ℝ => s ^ 2 / 2) s := by fun_prop
    rw [deriv_fun_sub hd1 hd2]
    simp
  have h3 : deriv (deriv (v 1 0 0 2)) 1 = -1 := by
    rw [h2]
    have hd1 : DifferentiableAt ℝ (fun _ : ℝ => (1 : ℝ)) 1 := by fun_prop
    have hd2 : DifferentiableAt ℝ (fun s : ℝ => s) 1 := by fun_prop
    rw [deriv_fun_sub hd1 hd2]
    simp
  have hv1 : v 1 0 0 2 1 = 1 / 2 := by
    unfold v; norm_num
  have := h 1 0 0 2 (by norm_num) le_rfl (by norm_num) 1 ⟨by norm_num, by norm_num⟩
  rw [h3, hv1] at this
  norm_num at this

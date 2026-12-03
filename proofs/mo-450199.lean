import OMAStatements.S_mo_450199
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450199.main) := by
  intro h
  have h1 := h 1 0 0 2 one_pos le_rfl two_pos 1 ⟨by norm_num, by norm_num⟩
  have hv : OMA.S_mo_450199.v 1 0 0 2 = fun s => 1 / 2 - 1 / 2 * (s - 1) ^ 2 := by
    funext s; simp only [OMA.S_mo_450199.v]; ring
  have hd1 : deriv (OMA.S_mo_450199.v 1 0 0 2) = fun s => -(s - 1) := by
    funext s
    rw [hv]
    have hd : HasDerivAt (fun s : ℝ => 1 / 2 - 1 / 2 * (s - 1) ^ 2) (-(s - 1)) s := by
      have := ((((hasDerivAt_id s).sub_const 1).pow 2).const_mul (1 / 2 : ℝ)).const_sub (1 / 2 : ℝ)
      exact this.congr_deriv (by simp only [id]; norm_num; try ring1)
    exact hd.deriv
  have hd2 : deriv (fun s : ℝ => -(s - 1)) 1 = -1 := by
    have e : (fun s : ℝ => -(s - 1)) = fun s => -s + 1 := by funext s; ring
    rw [e]
    exact ((hasDerivAt_neg (1 : ℝ)).add_const 1).deriv
  rw [hd1, hd2, hv] at h1
  norm_num at h1

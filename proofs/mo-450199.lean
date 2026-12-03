import OMAStatements.S_mo_450199
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450199.main) := by
  intro h
  have hd1 : ∀ s : ℝ, HasDerivAt (OMA.S_mo_450199.v 1 0 0 2) (-(s - 1)) s := by
    intro s
    have e : OMA.S_mo_450199.v 1 0 0 2 = fun s : ℝ => 1 / 2 * (1 - (s - 1) ^ 2) := by
      funext s; unfold OMA.S_mo_450199.v; ring
    rw [e]
    have := ((hasDerivAt_id s).sub_const 1).pow 2
    have := (this.const_sub 1).const_mul (1 / 2 : ℝ)
    exact this.congr_deriv (by simp)
  have hd : deriv (OMA.S_mo_450199.v 1 0 0 2) = fun s => -(s - 1) := by
    funext s; exact (hd1 s).deriv
  have hdd : deriv (deriv (OMA.S_mo_450199.v 1 0 0 2)) 1 = -1 := by
    rw [hd]
    have := ((hasDerivAt_id (1 : ℝ)).sub_const 1).neg
    exact this.deriv.trans (by norm_num)
  have key := h 1 0 0 2 one_pos le_rfl (by norm_num) 1 ⟨by norm_num, by norm_num⟩
  rw [hdd] at key
  unfold OMA.S_mo_450199.v at key
  norm_num at key

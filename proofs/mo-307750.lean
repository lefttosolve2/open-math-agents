import OMAStatements.S_mo_307750
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307750.main := by
  intro y
  refine ⟨by ring, ?_, by simp⟩
  have h1 : deriv (fun x : ℝ => (x + y - 1) ^ 2) = fun x => 2 * (x + y - 1) := by
    funext x
    have h0 : HasDerivAt (fun x : ℝ => x + y - 1) 1 x :=
      ((hasDerivAt_id x).add_const y).sub_const 1
    have h2 := h0.fun_pow 2
    have h : HasDerivAt (fun x : ℝ => (x + y - 1) ^ 2) (2 * (x + y - 1)) x :=
      h2.congr_deriv (by norm_num)
    exact h.deriv
  rw [h1]
  have h0 : HasDerivAt (fun x : ℝ => x + y - 1) 1 (1 - y) :=
    ((hasDerivAt_id (1 - y)).add_const y).sub_const 1
  have h3 : HasDerivAt (fun x : ℝ => 2 * (x + y - 1)) (2 * 1) (1 - y) := h0.const_mul 2
  rw [h3.deriv]
  norm_num

import OMAStatements.S_mo_145702
import Mathlib

/-!
The derivative of y + z + x is the sum of the three right-hand sides, which is zero by `ring`.
A function on ℝ with zero derivative everywhere is constant.
-/

theorem OMA.solution : type_of% @OMA.S_mo_145702.main := by
  intro a b w y z x hy hz hx t
  have hf : ∀ s, HasDerivAt (fun u => y u + z u + x u) 0 s := by
    intro s
    exact (((hy s).add (hz s)).add (hx s)).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0

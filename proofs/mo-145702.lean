import OMAStatements.S_mo_145702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145702.main := by
  intro α β w y z x hy hz hx t
  have hF : ∀ s, HasDerivAt (fun s => y s + z s + x s) 0 s := by
    intro s
    have h := ((hy s).add (hz s)).add (hx s)
    exact h.congr_deriv (by ring)
  have hd : Differentiable ℝ (fun s => y s + z s + x s) := fun s => (hF s).differentiableAt
  exact is_const_of_deriv_eq_zero hd (fun s => (hF s).deriv) t 0

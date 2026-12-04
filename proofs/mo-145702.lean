import OMAStatements.S_mo_145702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145702.main := by
  intro α β w y z x hy hz hx t
  have hd : ∀ s, HasDerivAt (fun s => y s + z s + x s) 0 s := by
    intro s
    have := ((hy s).add (hz s)).add (hx s)
    exact this.congr_deriv (by ring)
  have hdiff : Differentiable ℝ (fun s => y s + z s + x s) := fun s => (hd s).differentiableAt
  have := is_const_of_deriv_eq_zero hdiff (fun s => (hd s).deriv) t 0
  exact this

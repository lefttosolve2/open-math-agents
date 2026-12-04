import OMAStatements.S_mo_145702
import Mathlib

-- The sum y + z + x has derivative zero everywhere, hence is constant.
theorem OMA.solution : type_of% @OMA.S_mo_145702.main := by
  intro α β w y z x hy hz hx t
  have hd : ∀ s, HasDerivAt (fun s => y s + z s + x s) 0 s := by
    intro s
    have h := ((hy s).add (hz s)).add (hx s)
    have e : (-(1-α)*y s*w s - α*y s*z s) + ((1-α)*y s*w s + (α*y s-β)*z s) + β*z s = 0 := by
      ring
    rw [e] at h
    exact h
  have hdiff : Differentiable ℝ (fun s => y s + z s + x s) := fun s => (hd s).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff (fun s => (hd s).deriv) t 0

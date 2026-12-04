import OMAStatements.S_mo_145702

namespace OMA.P_mo_145702
open OMA.S_mo_145702

theorem solution : ∀ (α β : ℝ) (w y z x : ℝ → ℝ),
    (∀ t, HasDerivAt y (-(1-α)*y t*w t - α*y t*z t) t) →
    (∀ t, HasDerivAt z ((1-α)*y t*w t + (α*y t-β)*z t) t) →
    (∀ t, HasDerivAt x (β*z t) t) →
    ∀ t, y t + z t + x t = y 0 + z 0 + x 0 := by
  intro α β w y z x hy hz hx
  have hsum : ∀ t, HasDerivAt (fun s => y s + z s + x s) 0 t := by
    intro t
    have h := ((hy t).add (hz t)).add (hx t)
    have h0 : (-(1 - α) * y t * w t - α * y t * z t +
        ((1 - α) * y t * w t + (α * y t - β) * z t) + β * z t) = 0 := by ring
    rwa [h0] at h
  intro t
  exact is_const_of_deriv_eq_zero (fun s => (hsum s).differentiableAt) (fun s => (hsum s).deriv) t 0

end OMA.P_mo_145702

theorem OMA.solution : type_of% @OMA.S_mo_145702.main := OMA.P_mo_145702.solution

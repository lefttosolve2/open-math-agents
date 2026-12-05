import OMAStatements.S_mse_799218
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_799218.main := by
  intro f hc hd h1
  have hg : ContinuousOn (fun x => x * f x) (Set.Icc 0 1) := continuousOn_id.mul hc
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x => x * f x) (1 * f x + x * deriv f x) x := by
    intro x hx
    have hfx : DifferentiableAt ℝ f x := hd.differentiableAt (Ioo_mem_nhds hx.1 hx.2)
    exact (hasDerivAt_id' (x := x)).mul hfx.hasDerivAt
  obtain ⟨c, hc', hc0⟩ := exists_hasDerivAt_eq_zero (by norm_num : (0 : ℝ) < 1) hg (by simp [h1]) hderiv
  refine ⟨c, hc', ?_⟩
  have h2 : 1 * f c + c * deriv f c = 0 := hc0
  linarith

import OMAStatements.S_mse_2198004
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2198004.main := by
  intro f a b hab hc hd ha hb
  have hg : ContinuousOn (fun x => Real.exp (-x) * f x) (Set.Icc a b) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.mul hc
  obtain ⟨d, hd', hgd⟩ := exists_deriv_eq_zero hab hg (by simp [ha, hb])
  refine ⟨d, hd', ?_⟩
  have hfd : DifferentiableAt ℝ f d := hd.differentiableAt (Ioo_mem_nhds hd'.1 hd'.2)
  have h1 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-d)) d := by
    have := (hasDerivAt_neg' d).exp
    simpa using this
  have hder : deriv (fun x => Real.exp (-x) * f x) d = -Real.exp (-d) * f d + Real.exp (-d) * deriv f d :=
    (h1.mul hfd.hasDerivAt).deriv
  rw [hder] at hgd
  have hpos := Real.exp_pos (-d)
  have h2 : Real.exp (-d) * (deriv f d - f d) = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h | h
  · linarith
  · linarith

import OMAStatements.S_mo_238861
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_238861.main := by
  intro f g a hf hg
  refine ⟨?_, ?_⟩
  · intro x y
    have h1 : f y * g x - f x * g y = -(f x * g y - f y * g x) := by ring
    have h2 : y - x = -(x - y) := by ring
    rw [h1, h2, neg_div_neg_eq]
  · have hSf : Filter.Tendsto (slope f a) (nhdsWithin a {a}ᶜ) (nhds (deriv f a)) :=
      hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
    have hSg : Filter.Tendsto (slope g a) (nhdsWithin a {a}ᶜ) (nhds (deriv g a)) :=
      hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt
    have hfun : (fun x => (f x * g a - f a * g x) / (x - a))
        = fun x => slope f a x * g a - f a * slope g a x := by
      funext x
      simp only [slope_def_field]
      ring
    rw [hfun]
    exact (hSf.mul_const (g a)).sub (hSg.const_mul (f a))

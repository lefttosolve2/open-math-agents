import OMAStatements.S_mse_1866372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1866372.main := by
  intro f a b α hab hc hd ha hb
  have hg : ContinuousOn (fun x => Real.exp (α * x) * f x) (Set.Icc a b) := by
    have h1 : ContinuousOn (fun x => Real.exp (α * x)) (Set.Icc a b) := by fun_prop
    exact h1.mul hc
  have hgab : (fun x => Real.exp (α * x) * f x) a = (fun x => Real.exp (α * x) * f x) b := by
    simp only [ha, hb, mul_zero]
  obtain ⟨c, hc', hdc⟩ := exists_deriv_eq_zero hab hg hgab
  have hfd : HasDerivAt f (deriv f c) c :=
    ((hd c hc').differentiableAt (Ioo_mem_nhds hc'.1 hc'.2)).hasDerivAt
  have hed : HasDerivAt (fun x => Real.exp (α * x)) (Real.exp (α * c) * (α * 1)) c :=
    ((hasDerivAt_id' c).const_mul α).exp
  have hgd : HasDerivAt (fun x => Real.exp (α * x) * f x) (Real.exp (α * c) * (α * 1) * f c + Real.exp (α * c) * deriv f c) c := hed.mul hfd
  rw [hgd.deriv] at hdc
  refine ⟨c, hc', ?_⟩
  have hm : Real.exp (α * c) * (α * f c + deriv f c) = 0 := by linear_combination hdc
  exact (mul_eq_zero.mp hm).resolve_left (Real.exp_pos (α * c)).ne'

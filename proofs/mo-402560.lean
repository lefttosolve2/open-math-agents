import OMAStatements.S_mo_402560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402560.main := by
  refine ⟨Ideal.span {(Polynomial.X - Polynomial.C 1 : Polynomial ℂ)}, ?_, ?_⟩
  · rw [Ne, Ideal.span_singleton_eq_top]
    exact Polynomial.not_isUnit_X_sub_C 1
  · intro f hf hper hJ
    have hd : ∀ t : ℝ, deriv f t = f t := by
      intro t
      have h := hJ (Polynomial.X - Polynomial.C 1) (Ideal.subset_span rfl) t
      rw [Polynomial.natDegree_X_sub_C] at h
      simp [Finset.sum_range_succ, Polynomial.coeff_X, Polynomial.coeff_one] at h
      linear_combination h
    have hdiff : Differentiable ℝ f := (hf 1).differentiable (by norm_num)
    let g : ℝ → ℂ := fun t => f t * Complex.exp (-(t : ℂ))
    have hg : ∀ t, HasDerivAt g 0 t := by
      intro t
      have h1 : HasDerivAt f (f t) t := by
        have := (hdiff t).hasDerivAt
        rwa [hd t] at this
      have h2 : HasDerivAt (fun s : ℝ => Complex.exp (-(s : ℂ))) (Complex.exp (-(t : ℂ)) * (-1)) t := by
        have h3 : HasDerivAt (fun s : ℝ => -(s : ℂ)) (-1) t :=
          (Complex.ofRealCLM.hasDerivAt (x := t)).neg
        exact (Complex.hasDerivAt_exp _).comp t h3
      have h4 := h1.mul h2
      have e : f t * Complex.exp (-(t : ℂ)) + f t * (Complex.exp (-(t : ℂ)) * (-1)) = 0 := by ring
      rw [e] at h4
      exact h4
    have hconst : ∀ t, g t = g 0 := by
      intro t
      have hdg : Differentiable ℝ g := fun s => (hg s).differentiableAt
      exact is_const_of_deriv_eq_zero hdg (fun s => (hg s).deriv) t 0
    have h01 : f 1 = f 0 := by simpa using hper 0
    have h1 := hconst 1
    simp only [g] at h1
    have hf0 : f 0 = 0 := by
      rw [h01] at h1
      simp only [Complex.ofReal_one, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one] at h1
      have hne : Complex.exp (-1) ≠ 1 := by
        intro h
        have h5 : Complex.exp (-1) = ((Real.exp (-1) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; simp
        rw [h5] at h
        have h6 : Real.exp (-1) = 1 := by exact_mod_cast h
        rw [Real.exp_eq_one_iff] at h6
        norm_num at h6
      have : f 0 * (Complex.exp (-1) - 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd (sub_eq_zero.1 h) hne
    funext t
    have ht := hconst t
    simp only [g, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one, hf0] at ht
    have := Complex.exp_ne_zero (-(t : ℂ))
    simpa [this] using ht

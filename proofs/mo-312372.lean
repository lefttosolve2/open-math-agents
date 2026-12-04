import OMAStatements.S_mo_312372
import Mathlib

namespace OMA.MO312372

open Real Complex MeasureTheory

/-- One-dimensional Gaussian with a linear term. -/
lemma gauss_lin (c a : ℝ) (hc : 0 < c) :
    ∫ x : ℝ, Real.exp (-c * x ^ 2 + a * x) = √(π / c) * Real.exp (a ^ 2 / (4 * c)) := by
  have h : ∀ x : ℝ, Real.exp (-c * x ^ 2 + a * x)
      = Real.exp (a ^ 2 / (4 * c)) * Real.exp (-c * (x - a / (2 * c)) ^ 2) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [h]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun x => Real.exp (-c * x ^ 2)) (a / (2 * c)),
    integral_gaussian]
  ring

lemma gauss2 (c a b : ℝ) (hc : 0 < c) :
    ∫ q : ℝ × ℝ, Real.exp (-c * q.1 ^ 2 + a * q.1) * Real.exp (-c * q.2 ^ 2 + b * q.2)
      = π / c * Real.exp ((a ^ 2 + b ^ 2) / (4 * c)) := by
  have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ => Real.exp (-c * x ^ 2 + a * x)) (fun y : ℝ => Real.exp (-c * y ^ 2 + b * y))
  rw [← Measure.volume_eq_prod] at this
  rw [this, gauss_lin c a hc, gauss_lin c b hc]
  have h1 : √(π / c) * √(π / c) = π / c := Real.mul_self_sqrt (by positivity)
  calc √(π / c) * Real.exp (a ^ 2 / (4 * c)) * (√(π / c) * Real.exp (b ^ 2 / (4 * c)))
      = (√(π / c) * √(π / c)) * (Real.exp (a ^ 2 / (4 * c)) * Real.exp (b ^ 2 / (4 * c))) := by
        ring
    _ = π / c * Real.exp ((a ^ 2 + b ^ 2) / (4 * c)) := by
        rw [h1, ← Real.exp_add, add_div]

end OMA.MO312372

open OMA.MO312372 Real Complex MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_312372.main := by
  intro σ s C0 N r hσ hs
  set S : ℝ := ∑ k, ‖r k‖ ^ 2 with hS
  set c : ℝ := N / (2 * σ ^ 2) + 1 / (2 * s ^ 2) with hcdef
  have hc : 0 < c := by positivity
  set K0 : ℝ := C0 * Real.exp (-(1 / (2 * σ ^ 2)) * S) * (1 / s ^ 2) * (1 / (2 * π)) with hK0
  refine ⟨K0 * (π / c), 1 / (2 * c * σ ^ 2), fun Y θc => ?_⟩
  set W : ℂ := Y * Complex.exp (-(θc * Complex.I)) with hW
  set u : ℝ := W.re
  set v : ℝ := W.im
  -- the integrand in Cartesian coordinates
  let F : ℝ × ℝ → ℝ := fun q =>
    K0 * (Real.exp (-c * q.1 ^ 2 + (u / σ ^ 2) * q.1) *
      Real.exp (-c * q.2 ^ 2 + (-v / σ ^ 2) * q.2))
  have hpt : ∀ p : ℝ × ℝ,
      C0 * Real.exp (-(1 / (2 * σ ^ 2)) *
            ((∑ k, ‖r k‖ ^ 2)
              - 2 * (Y * ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I))
                  * Complex.exp (-(θc * Complex.I))).re
              + ∑ _k : Fin N, ‖(p.1 : ℂ) * Complex.exp (p.2 * Complex.I)‖ ^ 2))
          * (p.1 / s ^ 2 * Real.exp (-p.1 ^ 2 / (2 * s ^ 2))) * (1 / (2 * π))
        = p.1 • F (polarCoord.symm p) := by
    intro p
    have hre : (Y * ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I))
        * Complex.exp (-(θc * Complex.I))).re = u * (p.1 * Real.cos p.2) - v * (p.1 * Real.sin p.2) := by
      have : Y * ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) * Complex.exp (-(θc * Complex.I))
          = W * ((p.1 * Real.cos p.2 : ℝ) + (p.1 * Real.sin p.2 : ℝ) * Complex.I) := by
        rw [hW, Complex.exp_mul_I]
        push_cast
        ring
      rw [this, Complex.mul_re]
      simp [u, v, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    have hnorm : ‖(p.1 : ℂ) * Complex.exp (p.2 * Complex.I)‖ ^ 2 = p.1 ^ 2 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
    rw [hre, hnorm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      polarCoord_symm_apply, smul_eq_mul, F, hK0, hcdef, ← hS]
    have hcs : Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq p.2
    have e1 : (p.1 * Real.cos p.2) ^ 2 = p.1 ^ 2 * Real.cos p.2 ^ 2 := by ring
    rw [show Real.exp (-(N / (2 * σ ^ 2) + 1 / (2 * s ^ 2)) * (p.1 * Real.cos p.2) ^ 2
          + u / σ ^ 2 * (p.1 * Real.cos p.2)) *
        Real.exp (-(N / (2 * σ ^ 2) + 1 / (2 * s ^ 2)) * (p.1 * Real.sin p.2) ^ 2
          + -v / σ ^ 2 * (p.1 * Real.sin p.2))
        = Real.exp (-(N / (2 * σ ^ 2) + 1 / (2 * s ^ 2)) * p.1 ^ 2
          + (u * (p.1 * Real.cos p.2) - v * (p.1 * Real.sin p.2)) / σ ^ 2) by
      rw [← Real.exp_add]; congr 1
      have : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        nlinarith [hcs]
      field_simp
      linear_combination (-(N:ℝ) * s ^ 2 - σ ^ 2) * this]
    have hσ2 : σ ^ 2 ≠ 0 := by positivity
    have hs2 : s ^ 2 ≠ 0 := by positivity
    have key : Real.exp (-(1 / (2 * σ ^ 2)) * (S - 2 * (u * (p.1 * Real.cos p.2)
          - v * (p.1 * Real.sin p.2)) + N * p.1 ^ 2)) * Real.exp (-p.1 ^ 2 / (2 * s ^ 2))
        = Real.exp (-(1 / (2 * σ ^ 2)) * S) * Real.exp (-(N / (2 * σ ^ 2) + 1 / (2 * s ^ 2)) * p.1 ^ 2
          + (u * (p.1 * Real.cos p.2) - v * (p.1 * Real.sin p.2)) / σ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
    calc _ = p.1 * (C0 * (1 / s ^ 2) * (1 / (2 * π))) *
          (Real.exp (-(1 / (2 * σ ^ 2)) * (S - 2 * (u * (p.1 * Real.cos p.2)
          - v * (p.1 * Real.sin p.2)) + N * p.1 ^ 2)) * Real.exp (-p.1 ^ 2 / (2 * s ^ 2))) := by
            ring
      _ = _ := by rw [key]; ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p _ => hpt p)]
  have hT : Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π = polarCoord.target := rfl
  rw [hT, integral_comp_polarCoord_symm F]
  simp only [F]
  rw [integral_const_mul, gauss2 c (u / σ ^ 2) (-v / σ ^ 2) hc]
  have hY : ‖Y‖ ^ 2 = u ^ 2 + v ^ 2 := by
    have : ‖Y‖ = ‖W‖ := by
      rw [hW, norm_mul, show (-(θc * Complex.I)) = ((-θc : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [this, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hY]
  have hσ2 : σ ^ 2 ≠ 0 := by positivity
  have hc0 : c ≠ 0 := hc.ne'
  have hexp : ((u / σ ^ 2) ^ 2 + (-v / σ ^ 2) ^ 2) / (4 * c)
      = 1 / (2 * c * σ ^ 2) / (2 * σ ^ 2) * (u ^ 2 + v ^ 2) := by
    field_simp
    ring
  rw [hexp]
  ring

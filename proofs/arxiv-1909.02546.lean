import OMAStatements.S_arxiv_1909_02546

namespace OMA.X_arxiv_1909_02546
open MeasureTheory ProbabilityTheory OMA.S_arxiv_1909_02546

theorem htanh (y : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh y ^ 2) y := by
  have := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) (Real.cosh_pos y).ne'
  have hc := (Real.cosh_pos y).ne'
  refine (this.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by simp [Real.tanh_eq_sinh_div_cosh])
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem hu (θ T t : ℝ) : HasDerivAt (fun t => θ * (T - t)) (-θ) t := by
  have := ((hasDerivAt_id t).const_sub T).const_mul θ
  simpa using this

theorem htc (θ T t : ℝ) : HasDerivAt (fun t => Real.tanh (θ * (T - t)))
    ((1 - Real.tanh (θ * (T - t)) ^ 2) * (-θ)) t :=
  (htanh _).comp t (hu θ T t)

theorem part1 (θ z T : ℝ) (hθ : 0 < θ) :
    (∀ t, HasDerivAt (Vf θ T) (Vf θ T t ^ 2 - θ ^ 2) t) ∧
    (∀ t, HasDerivAt (bf θ z T) (Vf θ T t * bf θ z T t - z) t) ∧
    (∀ t, HasDerivAt (fun s => 2 * γf θ z T s) (bf θ z T t ^ 2 - Vf θ T t) t) ∧
    Vf θ T T = 0 ∧ bf θ z T T = 0 ∧ γf θ z T T = 0 := by
  have hθ0 : θ ≠ 0 := hθ.ne'
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, ?_, ?_, ?_⟩
  · have := (htc θ T t).const_mul θ
    refine this.congr_deriv ?_
    simp only [Vf]; ring
  · have := (htc θ T t).const_mul (z / θ)
    refine this.congr_deriv ?_
    simp only [Vf, bf]; field_simp; ring
  · have e : (fun s => 2 * γf θ z T s) = fun s => Real.log (Real.cosh (θ * (T - s))) +
        z ^ 2 / θ ^ 3 * (-(θ * (T - s)) + Real.tanh (θ * (T - s))) := by
      funext s; unfold γf; ring
    rw [e]
    have hl := ((Real.hasDerivAt_cosh _).comp t (hu θ T t)).log (Real.cosh_pos _).ne'
    simp only [Function.comp_apply] at hl
    have hr := (((hu θ T t).neg).add (htc θ T t)).const_mul (z ^ 2 / θ ^ 3)
    refine (hl.add hr).congr_deriv ?_
    simp only [Vf, bf]
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc := (Real.cosh_pos (θ * (T - t))).ne'
    field_simp
    ring
  · simp [Vf]
  · simp [bf]
  · simp [γf]

end OMA.X_arxiv_1909_02546

open MeasureTheory ProbabilityTheory OMA.S_arxiv_1909_02546 OMA.X_arxiv_1909_02546 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_02546.main := by
  refine ⟨fun θ z T hθ => part1 θ z T hθ, ?_⟩
  intro θ T hθ hT
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hT0 : T ≠ 0 := hT.ne'
  have hx : 0 < θ * T := mul_pos hθ hT
  have hv : ((θ ^ 2 / T).toNNReal : ℝ) = θ ^ 2 / T := Real.coe_toNNReal _ (by positivity)
  have hv0 : (θ ^ 2 / T).toNNReal ≠ 0 := by
    rw [Ne, ← NNReal.coe_eq_zero, hv]; exact (by positivity : (0:ℝ) < θ ^ 2 / T).ne'
  have hsh : 0 < Real.sinh (θ * T) := Real.sinh_pos_iff.mpr hx
  have hch : 0 < Real.cosh (θ * T) := Real.cosh_pos _
  have hth : 0 < Real.tanh (θ * T) := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hsh hch
  set B := Real.tanh (θ * T) / (2 * θ ^ 3) with hB
  set L := Real.log (Real.cosh (θ * T)) with hL
  have hfun : ∀ z : ℝ, gaussianPDFReal 0 (θ ^ 2 / T).toNNReal z • Real.exp (-(γf θ z T 0)) =
      ((√(2 * Real.pi * (θ ^ 2 / T)))⁻¹ * Real.exp (-L / 2)) * Real.exp (-B * z ^ 2) := by
    intro z
    simp only [gaussianPDFReal, smul_eq_mul, hv]
    rw [mul_assoc _ (Real.exp _) (Real.exp _), mul_assoc _ (Real.exp _) (Real.exp _),
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    unfold γf
    rw [sub_zero, hB, hL]
    field_simp
    ring
  rw [integral_gaussianReal_eq_integral_smul hv0]
  simp_rw [hfun]
  rw [integral_const_mul, integral_gaussian]
  have hE : Real.exp (-L / 2) = √((Real.cosh (θ * T))⁻¹) := by
    rw [← Real.sqrt_sq (Real.exp_pos _).le]
    congr 1
    rw [sq, ← Real.exp_add, show -L / 2 + -L / 2 = -L by ring, Real.exp_neg, hL,
      Real.exp_log hch]
  rw [hE, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  congr 1
  rw [hB, Real.tanh_eq_sinh_div_cosh]
  field_simp

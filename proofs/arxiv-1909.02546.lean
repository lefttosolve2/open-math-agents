import OMAStatements.S_arxiv_1909_02546

open OMA.S_arxiv_1909_02546
open Real ProbabilityTheory MeasureTheory

namespace OMA.P_arxiv_1909_02546

lemma hu (θ T t : ℝ) : HasDerivAt (fun s => θ * (T - s)) (-θ) t := by
  have := ((hasDerivAt_id t).const_sub T).const_mul θ
  simpa using this

lemma htanh (θ T t : ℝ) :
    HasDerivAt (fun s => Real.tanh (θ * (T - s))) (-θ / Real.cosh (θ * (T - t)) ^ 2) t := by
  have h1 := (hu θ T t).sinh
  have h2 := (hu θ T t).cosh
  have hc : Real.cosh (θ * (T - t)) ≠ 0 := (Real.cosh_pos _).ne'
  have h3 := h1.div h2 hc
  have hfun : (fun s => Real.tanh (θ * (T - s))) = fun s => Real.sinh (θ * (T - s)) / Real.cosh (θ * (T - s)) := by
    funext s; rw [Real.tanh_eq_sinh_div_cosh]
  rw [hfun]
  have e : -θ / Real.cosh (θ * (T - t)) ^ 2 = (Real.cosh (θ * (T - t)) * -θ * Real.cosh (θ * (T - t)) -
      Real.sinh (θ * (T - t)) * (Real.sinh (θ * (T - t)) * -θ)) / Real.cosh (θ * (T - t)) ^ 2 := by
    have := Real.cosh_sq (θ * (T - t))
    congr 1
    linear_combination θ * this
  rw [e]
  exact h3


lemma odeV (θ T t : ℝ) : HasDerivAt (Vf θ T) (Vf θ T t ^ 2 - θ ^ 2) t := by
  have h := (htanh θ T t).const_mul θ
  have hc : Real.cosh (θ * (T - t)) ≠ 0 := (Real.cosh_pos _).ne'
  have e : Vf θ T t ^ 2 - θ ^ 2 = θ * (-θ / Real.cosh (θ * (T - t)) ^ 2) := by
    simp only [Vf, Real.tanh_eq_sinh_div_cosh]
    have := Real.cosh_sq (θ * (T - t))
    field_simp
    linear_combination (-θ^2) * this
  rw [e]
  exact h

lemma odeb (θ z T t : ℝ) (hθ : 0 < θ) :
    HasDerivAt (bf θ z T) (Vf θ T t * bf θ z T t - z) t := by
  have h := (htanh θ T t).const_mul (z / θ)
  have hc : Real.cosh (θ * (T - t)) ≠ 0 := (Real.cosh_pos _).ne'
  have e : Vf θ T t * bf θ z T t - z = z / θ * (-θ / Real.cosh (θ * (T - t)) ^ 2) := by
    simp only [Vf, bf, Real.tanh_eq_sinh_div_cosh]
    have := Real.cosh_sq (θ * (T - t))
    field_simp
    linear_combination (-z) * this
  rw [e]
  exact h

lemma odeγ (θ z T t : ℝ) (hθ : 0 < θ) :
    HasDerivAt (fun s => 2 * γf θ z T s) (bf θ z T t ^ 2 - Vf θ T t) t := by
  have hc : Real.cosh (θ * (T - t)) ≠ 0 := (Real.cosh_pos _).ne'
  have hl := (hu θ T t).cosh.log hc
  have h := (hl.add (((hu θ T t).neg.add (htanh θ T t)).const_mul (z ^ 2 / θ ^ 3)))
  have hfun : (fun s => 2 * γf θ z T s) = fun s => Real.log (Real.cosh (θ * (T - s))) +
      z ^ 2 / θ ^ 3 * (-(θ * (T - s)) + Real.tanh (θ * (T - s))) := by
    funext s; simp only [γf]; ring
  rw [hfun]
  have e : bf θ z T t ^ 2 - Vf θ T t = Real.sinh (θ * (T - t)) * -θ / Real.cosh (θ * (T - t)) +
      z ^ 2 / θ ^ 3 * (- -θ + -θ / Real.cosh (θ * (T - t)) ^ 2) := by
    simp only [Vf, bf, Real.tanh_eq_sinh_div_cosh]
    have := Real.cosh_sq (θ * (T - t))
    field_simp
    linear_combination (-z^2) * this
  rw [e]
  exact h

theorem odeAll : ∀ θ z T : ℝ, 0 < θ →
    (∀ t, HasDerivAt (Vf θ T) (Vf θ T t ^ 2 - θ ^ 2) t) ∧
    (∀ t, HasDerivAt (bf θ z T) (Vf θ T t * bf θ z T t - z) t) ∧
    (∀ t, HasDerivAt (fun s => 2 * γf θ z T s) (bf θ z T t ^ 2 - Vf θ T t) t) ∧
    Vf θ T T = 0 ∧ bf θ z T T = 0 ∧ γf θ z T T = 0 := by
  intro θ z T hθ
  refine ⟨odeV θ T, fun t => odeb θ z T t hθ, fun t => odeγ θ z T t hθ, ?_, ?_, ?_⟩ <;>
    simp [Vf, bf, γf]

theorem mix : ∀ θ T : ℝ, 0 < θ → 0 < T →
    ∫ z, Real.exp (-(γf θ z T 0)) ∂(gaussianReal 0 (θ ^ 2 / T).toNNReal) =
      Real.sqrt (θ * T / Real.sinh (θ * T)) := by
  intro θ T hθ hT
  have hv0 : 0 < θ ^ 2 / T := by positivity
  have hv : (θ ^ 2 / T).toNNReal ≠ 0 := by
    simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hv0
  rw [integral_gaussianReal_eq_integral_smul hv]
  have hcoe : ((θ ^ 2 / T).toNNReal : ℝ) = θ ^ 2 / T := Real.coe_toNNReal _ hv0.le
  set L := Real.log (Real.cosh (θ * T)) with hL
  set τ := Real.tanh (θ * T) with hτ
  have hsh : 0 < Real.sinh (θ * T) := Real.sinh_pos_iff.mpr (by positivity)
  have hch : 0 < Real.cosh (θ * T) := Real.cosh_pos _
  have hτpos : 0 < τ := by rw [hτ, Real.tanh_eq_sinh_div_cosh]; positivity
  set β := τ / (2 * θ ^ 3) with hβ
  set K := (Real.sqrt (2 * π * (θ ^ 2 / T)))⁻¹ * Real.exp (-L / 2) with hK
  have hfun : (fun z : ℝ => gaussianPDFReal 0 (θ ^ 2 / T).toNNReal z • Real.exp (-(γf θ z T 0))) =
      fun z => K * Real.exp (-β * z ^ 2) := by
    funext z
    simp only [gaussianPDFReal, smul_eq_mul, hcoe, γf, sub_zero]
    rw [hK]
    simp only [mul_assoc, ← Real.exp_add]
    congr 2
    rw [hβ, hL, hτ]
    field_simp
    ring
  rw [hfun, integral_const_mul, integral_gaussian]
  -- algebra
  have hA : 0 < K * Real.sqrt (π / β) := by
    rw [hK]; have : 0 < β := by positivity
    have : 0 < 2 * π * (θ ^ 2 / T) := by positivity
    positivity
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos hA]
  have hexp : Real.exp (-L / 2) * Real.exp (-L / 2) = (Real.cosh (θ * T))⁻¹ := by
    rw [← Real.exp_add, show -L / 2 + -L / 2 = -L by ring, Real.exp_neg, hL, Real.exp_log hch]
  have hs1 : Real.sqrt (2 * π * (θ ^ 2 / T)) * Real.sqrt (2 * π * (θ ^ 2 / T)) = 2 * π * (θ ^ 2 / T) :=
    Real.mul_self_sqrt (by positivity)
  have hs2 : Real.sqrt (π / β) * Real.sqrt (π / β) = π / β :=
    Real.mul_self_sqrt (by positivity)
  have e1 : K * Real.sqrt (π / β) * (K * Real.sqrt (π / β)) =
      (Real.sqrt (2 * π * (θ ^ 2 / T)) * Real.sqrt (2 * π * (θ ^ 2 / T)))⁻¹ *
      (Real.exp (-L / 2) * Real.exp (-L / 2)) * (Real.sqrt (π / β) * Real.sqrt (π / β)) := by
    rw [hK, mul_inv]; ring
  rw [e1, hexp, hs1, hs2, hβ, hτ, Real.tanh_eq_sinh_div_cosh]
  field_simp

end OMA.P_arxiv_1909_02546

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_02546.main :=
  ⟨OMA.P_arxiv_1909_02546.odeAll, OMA.P_arxiv_1909_02546.mix⟩

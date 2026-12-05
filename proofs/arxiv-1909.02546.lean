import OMAStatements.S_arxiv_1909_02546
import Mathlib

namespace Ax190902546

open OMA.S_arxiv_1909_02546

theorem hasDerivAt_tanh (u : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh u ^ 2) u := by
  have hc : Real.cosh u ≠ 0 := ne_of_gt (Real.cosh_pos u)
  have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hc
  have e : (Real.sinh / Real.cosh) = Real.tanh :=
    funext (fun y => (Real.tanh_eq_sinh_div_cosh y).symm)
  rw [e] at h
  refine h.congr_deriv ?_
  rw [div_eq_iff (pow_ne_zero 2 hc), Real.tanh_eq_sinh_div_cosh, div_pow, sub_mul, one_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 hc)]
  ring

theorem lin (θ T t : ℝ) : HasDerivAt (fun s : ℝ => θ * (T - s)) (-θ) t := by
  have h := ((hasDerivAt_id t).const_sub T).const_mul θ
  simpa using h

theorem tanh_comp (θ T t : ℝ) :
    HasDerivAt (fun s => Real.tanh (θ * (T - s)))
      (-(θ * (1 - Real.tanh (θ * (T - t)) ^ 2))) t := by
  have h := (hasDerivAt_tanh (θ * (T - t))).comp t (lin θ T t)
  refine HasDerivAt.congr_deriv h ?_
  ring

theorem part1 (θ z T : ℝ) (hθ : 0 < θ) :
    (∀ t, HasDerivAt (Vf θ T) (Vf θ T t ^ 2 - θ ^ 2) t) ∧
    (∀ t, HasDerivAt (bf θ z T) (Vf θ T t * bf θ z T t - z) t) ∧
    (∀ t, HasDerivAt (fun s => 2 * γf θ z T s) (bf θ z T t ^ 2 - Vf θ T t) t) ∧
    Vf θ T T = 0 ∧ bf θ z T T = 0 ∧ γf θ z T T = 0 := by
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, ?_, ?_, ?_⟩
  · exact ((tanh_comp θ T t).const_mul θ).congr_deriv (by unfold Vf; ring)
  · refine ((tanh_comp θ T t).const_mul (z / θ)).congr_deriv ?_
    unfold Vf bf
    field_simp
    ring
  · have hlin := lin θ T t
    have hc : Real.cosh (θ * (T - t)) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    have hcosh := (Real.hasDerivAt_cosh (θ * (T - t))).comp t hlin
    have hlog := (Real.hasDerivAt_log hc).comp t hcosh
    have hsum := hlog.add (((hlin.neg).add (tanh_comp θ T t)).const_mul (z ^ 2 / θ ^ 3))
    have e : (fun s => 2 * γf θ z T s) = fun s => Real.log (Real.cosh (θ * (T - s)))
        + z ^ 2 / θ ^ 3 * (-(θ * (T - s)) + Real.tanh (θ * (T - s))) := by
      funext s
      unfold γf
      ring
    rw [e]
    refine HasDerivAt.congr_deriv hsum ?_
    unfold bf Vf
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  · simp [Vf]
  · simp [bf]
  · simp [γf]

theorem part2 (θ T : ℝ) (hθ : 0 < θ) (hT : 0 < T) :
    ∫ z, Real.exp (-(γf θ z T 0)) ∂(ProbabilityTheory.gaussianReal 0 (θ ^ 2 / T).toNNReal)
      = Real.sqrt (θ * T / Real.sinh (θ * T)) := by
  have hu : 0 < θ * T := mul_pos hθ hT
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  have hT0 : T ≠ 0 := ne_of_gt hT
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hv : (θ ^ 2 / T).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    positivity
  have hvr : (((θ ^ 2 / T).toNNReal : NNReal) : ℝ) = θ ^ 2 / T :=
    Real.coe_toNNReal _ (by positivity)
  have hC : 0 < Real.cosh (θ * T) := Real.cosh_pos _
  have hC0 : Real.cosh (θ * T) ≠ 0 := ne_of_gt hC
  have hS : 0 < Real.sinh (θ * T) := Real.sinh_pos_iff.mpr hu
  have hS0 : Real.sinh (θ * T) ≠ 0 := ne_of_gt hS
  have hτ : Real.tanh (θ * T) = Real.sinh (θ * T) / Real.cosh (θ * T) :=
    Real.tanh_eq_sinh_div_cosh _
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = Real.sinh (θ * T) / (2 * θ ^ 3 * Real.cosh (θ * T)) := ⟨_, rfl⟩
  have hβpos : 0 < β := by
    rw [hβ]
    positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (Real.sqrt (2 * Real.pi * (θ ^ 2 / T)))⁻¹
      * Real.exp (-(Real.log (Real.cosh (θ * T)) / 2)) := ⟨_, rfl⟩
  have hpt : ∀ z : ℝ, ProbabilityTheory.gaussianPDFReal 0 (θ ^ 2 / T).toNNReal z
      • Real.exp (-(γf θ z T 0)) = K * Real.exp (-β * z ^ 2) := by
    intro z
    rw [ProbabilityTheory.gaussianPDFReal, hvr, smul_eq_mul, hK]
    have e3 : ∀ a x y w : ℝ, x + y = w → a * Real.exp x * Real.exp y = a * Real.exp w := by
      intro a x y w h
      rw [mul_assoc, ← Real.exp_add, h]
    have E : -(z - 0) ^ 2 / (2 * (θ ^ 2 / T)) + -(γf θ z T 0)
        = -(Real.log (Real.cosh (θ * T)) / 2) + -β * z ^ 2 := by
      unfold γf
      rw [sub_zero, sub_zero, hτ, hβ]
      field_simp
      ring
    rw [e3 _ _ _ _ E, e3 _ _ _ _ rfl]
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv]
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, integral_gaussian]
  have hKnn : 0 ≤ K := by
    rw [hK]
    positivity
  have hL : 0 ≤ K * Real.sqrt (Real.pi / β) := by positivity
  rw [← Real.sqrt_sq hL]
  congr 1
  have e2 : -(Real.log (Real.cosh (θ * T)) / 2) + -(Real.log (Real.cosh (θ * T)) / 2)
      = -Real.log (Real.cosh (θ * T)) := by ring
  rw [mul_pow, Real.sq_sqrt (by positivity), hK, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
    sq (Real.exp _), ← Real.exp_add, e2, Real.exp_neg, Real.exp_log hC, hβ]
  field_simp

end Ax190902546

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_02546.main := ⟨fun θ z T hθ => Ax190902546.part1 θ z T hθ, fun θ T hθ hT => Ax190902546.part2 θ T hθ hT⟩

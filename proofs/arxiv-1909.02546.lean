import OMAStatements.S_arxiv_1909_02546
import Mathlib

open MeasureTheory ProbabilityTheory OMA.S_arxiv_1909_02546

theorem OMA.tanh_hasDerivAt_aux (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h : HasDerivAt (fun y => Real.sinh y / Real.cosh y)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have e : Real.tanh = fun y => Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [e]
  refine h.congr_deriv ?_
  field_simp

theorem OMA.inner_hasDerivAt_aux (θ T t : ℝ) :
    HasDerivAt (fun s : ℝ => θ * (T - s)) (-θ) t := by
  have h : HasDerivAt (fun s : ℝ => θ * (T - s)) (θ * (-1)) t :=
    ((hasDerivAt_id t).const_sub T).const_mul θ
  exact h.congr_deriv (by ring)

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_02546.main := by
  refine ⟨?_, ?_⟩
  · intro θ z T hθ
    have hθ0 : θ ≠ 0 := hθ.ne'
    have htan : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.tanh (θ * (T - s)))
        ((1 - Real.tanh (θ * (T - t)) ^ 2) * (-θ)) t := fun t =>
      (OMA.tanh_hasDerivAt_aux _).comp t (OMA.inner_hasDerivAt_aux θ T t)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      have h := (htan t).const_mul θ
      exact h.congr_deriv (by simp only [Vf]; ring)
    · intro t
      have h := (htan t).const_mul (z / θ)
      exact h.congr_deriv (by simp only [Vf, bf]; field_simp; ring)
    · intro t
      have hc : ∀ s : ℝ, Real.cosh (θ * (T - s)) ≠ 0 := fun s => (Real.cosh_pos _).ne'
      have hcosh : HasDerivAt (fun s : ℝ => Real.cosh (θ * (T - s)))
          (Real.sinh (θ * (T - t)) * (-θ)) t :=
        (Real.hasDerivAt_cosh _).comp t (OMA.inner_hasDerivAt_aux θ T t)
      have hlog := hcosh.log (hc t)
      have hlin := (OMA.inner_hasDerivAt_aux θ T t).neg
      have h2 := (hlin.add (htan t)).const_mul (z ^ 2 / θ ^ 3)
      have h3 := hlog.add h2
      have e : (fun s => 2 * γf θ z T s) = fun s => Real.log (Real.cosh (θ * (T - s))) +
          z ^ 2 / θ ^ 3 * (-(θ * (T - s)) + Real.tanh (θ * (T - s))) := by
        funext s
        simp only [γf]
        ring
      rw [e]
      refine h3.congr_deriv ?_
      simp only [bf, Vf, Real.tanh_eq_sinh_div_cosh]
      field_simp
      ring
    · simp [Vf]
    · simp [bf]
    · simp [γf]
  · intro θ T hθ hT
    have hθ0 : θ ≠ 0 := hθ.ne'
    have hT0 : T ≠ 0 := hT.ne'
    set s := θ * T with hs
    have hs0 : 0 < s := mul_pos hθ hT
    have hsinh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs0
    have hcosh : 0 < Real.cosh s := Real.cosh_pos s
    have htanh : 0 < Real.tanh s := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hsinh hcosh
    set v : NNReal := (θ ^ 2 / T).toNNReal with hvdef
    have hvr : (v : ℝ) = θ ^ 2 / T := Real.coe_toNNReal _ (by positivity)
    have hv : v ≠ 0 := by
      intro h0
      have : (v : ℝ) = 0 := by rw [h0]; rfl
      rw [hvr] at this
      have : 0 < θ ^ 2 / T := by positivity
      linarith
    set L := Real.log (Real.cosh s) with hL
    set b := Real.tanh s / (2 * θ ^ 3) with hb
    have hb0 : 0 < b := by positivity
    set K := (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-L / 2) with hK
    have key : ∀ x : ℝ, gaussianPDFReal 0 v x • Real.exp (-(γf θ x T 0)) =
        K * Real.exp (-b * x ^ 2) := by
      intro x
      simp only [gaussianPDFReal, smul_eq_mul, γf, hK, sub_zero]
      simp only [mul_assoc, ← Real.exp_add]
      congr 2
      rw [hvr, hb, hL, hs]
      field_simp
      ring
    rw [integral_gaussianReal_eq_integral_smul hv]
    simp_rw [key]
    rw [integral_const_mul, integral_gaussian]
    have hY : 0 ≤ K * Real.sqrt (Real.pi / b) := by positivity
    have hsq : (K * Real.sqrt (Real.pi / b)) ^ 2 = s / Real.sinh s := by
      have h1 : Real.exp (-L / 2) ^ 2 = (Real.cosh s)⁻¹ := by
        rw [← Real.exp_nat_mul, hL]
        rw [show ((2 : ℕ) : ℝ) * (-Real.log (Real.cosh s) / 2) = -Real.log (Real.cosh s) by
          push_cast; ring]
        rw [Real.exp_neg, Real.exp_log hcosh]
      have h2 : (Real.sqrt (2 * Real.pi * v))⁻¹ ^ 2 = (2 * Real.pi * v)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (by positivity)]
      have h3 : Real.sqrt (Real.pi / b) ^ 2 = Real.pi / b := Real.sq_sqrt (by positivity)
      rw [mul_pow, hK, mul_pow, h1, h2, h3, hvr, hb, Real.tanh_eq_sinh_div_cosh, hs]
      have := Real.pi_pos
      field_simp
    rw [← hsq, Real.sqrt_sq hY]

import OMAStatements.S_arxiv_2609_38874

/-!
Proof of OMA.S_arxiv_2609_38874.main.

With `D = 1 - (s+1) X` and `K = r (1+B) X / D`, the Jacobian at `(1,1)` is
`!![r p - r B q/(1+B) - r X/D - r, -s r X/D; 1, -1]` (`K D / X = r (1+B)`), whose trace and
determinant are the paper's (21). For `p ≤ 1` the trace is negative and the determinant
positive; a root `μ = a + b i` of `μ² - T μ + Δ` has `b (2a - T) = 0`, and `b = 0`, `a ≥ 0`
is impossible, so `a < 0`.
-/

namespace OMA.P_arxiv_2609_38874

lemma roots_neg (T Δ : ℝ) (hT : T < 0) (hΔ : 0 < Δ) (μ : ℂ)
    (h : μ ^ 2 - (T : ℂ) * μ + (Δ : ℂ) = 0) : μ.re < 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.zero_im] at hre him
  by_contra hcon
  push Not at hcon
  have hb : μ.im * (2 * μ.re - T) = 0 := by linarith
  rcases mul_eq_zero.1 hb with h0 | h0
  · rw [h0] at hre
    nlinarith
  · linarith

end OMA.P_arxiv_2609_38874

open OMA.P_arxiv_2609_38874 OMA.S_arxiv_2609_38874 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_38874.main := by
  intro p q X B s r hp hq hX hXs hB hs hsr hrs
  have hs1 : 0 < s + 1 := by linarith
  have hD : 0 < 1 - (s + 1) * X := by
    have := (lt_div_iff₀ hs1).1 hXs
    linarith
  have hD1 : 1 - (s + 1) * X < 1 := by nlinarith
  have hr : 0 < r := by linarith
  have hB1 : 0 < 1 + B := by linarith
  have hDne : 1 - (s + 1) * X ≠ 0 := hD.ne'
  set w : Fin 2 → ℝ := ![1, 1] with hw
  have w0 : w 0 = 1 := rfl
  have w1 : w 1 = 1 := rfl
  refine ⟨?_, ?_⟩
  · have e0 : field p q X B s r w 0 = 0 := by
      simp only [field, Matrix.cons_val_zero]
      rw [w0, w1]
      simp only [Real.one_rpow, mul_one]
      generalize hDg : 1 - (s + 1) * X = D at hDne ⊢
      field_simp
      rw [← hDg]
      ring
    have e1 : field p q X B s r w 1 = 0 := by
      simp only [field, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [w0, w1]; ring
    funext i
    fin_cases i
    · exact e0
    · exact e1
  set a := r * p - r * B * q / (1 + B) - r * X / (1 - (s + 1) * X) - r with ha
  set b := -(s * r * X / (1 - (s + 1) * X)) with hb
  refine ⟨!![a, b; 1, -1], ?_, ?_, ?_, ?_⟩
  · have hx : HasFDerivAt (fun v : Fin 2 → ℝ => v 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) w :=
      hasFDerivAt_apply 0 w
    have hy : HasFDerivAt (fun v : Fin 2 → ℝ => v 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) w :=
      hasFDerivAt_apply 1 w
    have hpx := HasFDerivAt.rpow_const (p := p) hx (Or.inl (by rw [w0]; norm_num))
    have hqx := HasFDerivAt.rpow_const (p := q) hx (Or.inl (by rw [w0]; norm_num))
    have hden := HasFDerivAt.const_add 1 (HasFDerivAt.const_mul hqx B)
    have hne : 1 + B * w 0 ^ q ≠ 0 := by rw [w0, Real.one_rpow]; linarith
    have hinv := HasDerivAt.comp_hasFDerivAt (x := w) (hasDerivAt_inv hne) hden
    have hnum := HasFDerivAt.const_mul hpx (r * (1 + B) * X / (1 - (s + 1) * X))
    have hlin := HasFDerivAt.sub (HasFDerivAt.const_sub hx (1 / X)) (HasFDerivAt.const_mul hy s)
    have H0 := HasFDerivAt.sub (HasFDerivAt.mul (HasFDerivAt.mul hnum hinv) hlin)
      (HasFDerivAt.const_mul hx r)
    have H1 := HasFDerivAt.sub hx hy
    have C0 : HasFDerivAt (fun v => field p q X B s r v 0)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
          (LinearMap.toContinuousLinearMap (Matrix.toLin' !![a, b; 1, -1]))) w := by
      refine HasFDerivAt.congr_fderiv (HasFDerivAt.congr_of_eventuallyEq H0
        (Filter.Eventually.of_forall fun v => ?_)) ?_
      · simp only [field, Matrix.cons_val_zero, Function.comp_apply, Pi.mul_apply,
          Pi.sub_apply]
        rw [div_eq_mul_inv _ (1 + B * v 0 ^ q)]
      · refine ContinuousLinearMap.ext fun u => ?_
        have hJ : (Matrix.toLin' !![a, b; 1, -1] u) 0 = a * u 0 + b * u 1 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          LinearMap.coe_toContinuousLinearMap', hJ]
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, w0, w1, Real.one_rpow]
        simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, w0, w1, Real.one_rpow,
          mul_one, one_mul]
        rw [ha, hb]
        generalize hDg : 1 - (s + 1) * X = D at hDne ⊢
        field_simp
        rw [← hDg]
        ring
    have C1 : HasFDerivAt (fun v => field p q X B s r v 1)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
          (LinearMap.toContinuousLinearMap (Matrix.toLin' !![a, b; 1, -1]))) w := by
      refine HasFDerivAt.congr_fderiv (HasFDerivAt.congr_of_eventuallyEq H1
        (Filter.Eventually.of_forall fun v => ?_)) ?_
      · simp [field]
      · refine ContinuousLinearMap.ext fun u => ?_
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
    refine hasFDerivAt_pi'' fun i => ?_
    fin_cases i
    · exact C0
    · exact C1
  · rw [Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    rw [ha]
    generalize hDg : 1 - (s + 1) * X = D at hDne ⊢
    field_simp
    rw [← hDg]
    ring
  · rw [Matrix.det_fin_two_of]
    rw [ha, hb]
    generalize hDg : 1 - (s + 1) * X = D at hDne ⊢
    field_simp
    rw [← hDg]
    ring
  · intro hp1
    have htr : (!![a, b; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).trace = a - 1 := by
      rw [Matrix.trace_fin_two]; simp; ring
    have hdet : (!![a, b; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).det = -a - b := by
      rw [Matrix.det_fin_two_of]; ring
    have hT : a - 1 < 0 := by
      have t1 : 0 ≤ r * B * q / (1 + B) := by positivity
      have t2 : 0 ≤ r * X / (1 - (s + 1) * X) := by positivity
      have t3 : r * p ≤ r := by nlinarith
      rw [ha]; linarith
    have hΔ : 0 < -a - b := by
      have e : -a - b = r * B * q / (1 + B) + r * (1 - p * (1 - (s + 1) * X)) / (1 - (s + 1) * X) := by
        rw [ha, hb]
        generalize hDg : 1 - (s + 1) * X = D at hDne ⊢
        field_simp
        rw [← hDg]
        ring
      rw [e]
      have t1 : 0 ≤ r * B * q / (1 + B) := by positivity
      have t2 : 0 < 1 - p * (1 - (s + 1) * X) := by nlinarith
      have t3 : 0 < r * (1 - p * (1 - (s + 1) * X)) / (1 - (s + 1) * X) := by positivity
      linarith
    rw [htr, hdet]
    exact ⟨hT, hΔ, fun μ hμ => roots_neg _ _ hT hΔ μ hμ⟩

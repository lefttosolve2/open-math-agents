import OMAStatements.S_mo_47656
namespace Proof_S_mo_47656

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped Topology unitInterval

private noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1

private theorem q0 (p : Polynomial ℝ) : Integrable p.eval γ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.fun_add hq
  | monomial n a =>
    simpa only [eval_monomial] using
      (integrable_pow_of_integrable_exp_mul (t := 1) one_ne_zero
        (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1) (integrable_exp_mul_gaussianReal (-1)) n).const_mul a

private noncomputable def q1 (d : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d + 1), C ((k.factorial : ℝ)⁻¹ * iteratedDeriv k Real.sin 0) * X ^ k

private theorem q2 (d : ℕ) (x : ℝ) (hx : 0 ≠ x) :
    (q1 d).eval x = taylorWithinEval Real.sin d (uIcc 0 x) 0 x := by
  rw [taylor_within_apply, q1, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
    Real.contDiff_sin.contDiffAt left_mem_uIcc]
  simp only [eval_mul, eval_C, eval_pow, eval_X, sub_zero, smul_eq_mul]
  ring

private theorem q3 (n : ℕ) (x : ℝ) :
    |Real.sin x - (q1 (2*n+1)).eval x| ≤ x^(2*n+2) / ((2*n+2 : ℕ).factorial : ℝ) := by
  by_cases hx : 0 = x
  · subst x
    rw [q1, eval_finsetSum, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [zero_pow hk]
    · simp
  · obtain ⟨y, _, hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (n := 2*n+1) hx (f := Real.sin) Real.contDiff_sin.contDiffOn
    have hpow : 0 ≤ x^(2*n+2) := by
      rw [show 2*n+2 = 2*(n+1) by omega]
      exact (even_two.mul_right _).pow_nonneg _
    rw [q2 _ _ hx, hy, sub_zero, abs_div, abs_mul, abs_of_nonneg hpow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2*n+2 : ℕ).factorial : ℝ))]
    exact div_le_div_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_right (Real.abs_iteratedDeriv_sin_le_one (2*n+2) y) hpow)
      (by positivity)

private noncomputable def q4 (t x : ℝ) : I :=
  ⟨(1 + Real.sin (t*x))/2, ⟨by linarith [Real.neg_one_le_sin (t*x)],
    by linarith [Real.sin_le_one (t*x)]⟩⟩

private theorem q5 (t : ℝ) : Continuous (q4 t) := by
  apply Continuous.subtype_mk
  fun_prop

private theorem q6 (t x : ℝ) :
    (q4 (-t) x : ℝ) = 1 - (q4 t x : ℝ) := by
  simp only [q4, neg_mul, Real.sin_neg]
  ring

private noncomputable def q7 (t : ℝ) (n : ℕ) : Polynomial ℝ :=
  C (1/2) * (1 + (q1 (2*n+1)).comp (C t * X) +
    C (((2*n+2 : ℕ).factorial : ℝ)⁻¹) * (C t * X)^(2*n+2))

private theorem q8 (t x : ℝ) (n : ℕ) :
    (q4 t x : ℝ) ≤ (q7 t n).eval x ∧
    (q7 t n).eval x ≤ (q4 t x : ℝ) + |t*x|^(2*n+2) / ((2*n+2 : ℕ).factorial : ℝ) := by
  have h := abs_le.mp (q3 n (t*x))
  have hev : Even (2*n+2) := ⟨n+1, by omega⟩
  have habs : |t*x|^(2*n+2) = (t*x)^(2*n+2) := by
    rw [← abs_pow, abs_of_nonneg (hev.pow_nonneg _)]
  rw [habs]
  simp only [q7, eval_mul, eval_C, eval_add, eval_one, eval_comp, eval_X, eval_pow, q4]
  simp only [div_eq_mul_inv] at h ⊢
  constructor <;> linarith [h.1, h.2]

private theorem q9 (t x : ℝ) (n : ℕ) : 0 ≤ (q7 t n).eval x :=
  le_trans (q4 t x).property.1 (q8 t x n).1

private theorem qa (t x : ℝ) (n : ℕ) :
    (q7 t n).eval x ≤ 2 * Real.exp |t*x| := by
  have h := (q8 t x n).2
  linarith [(q4 t x).property.2, Real.pow_div_factorial_le_exp |t*x| (abs_nonneg (t*x)) (2*n+2),
    Real.one_le_exp (abs_nonneg (t*x))]

private theorem qb (t x : ℝ) :
    Tendsto (fun n ↦ (q7 t n).eval x) atTop (𝓝 ((q4 t x : ℝ))) := by
  have hm : Tendsto (fun n : ℕ ↦ 2*n+2) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by change n ≤ 2*n+2; omega) tendsto_id
  have he := (FloorSemiring.tendsto_pow_div_factorial_atTop |t*x|).comp hm
  have hu := tendsto_const_nhds (x := (q4 t x : ℝ)) |>.add he
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n ↦ (q8 t x n).1) (fun n ↦ (q8 t x n).2)

private noncomputable def qc (f : C(I, ℝ)) (d : ℕ) (k : Fin (d+1)) : ℝ :=
  (d.choose k : ℝ) * f (bernstein.z k)

private noncomputable def qd (f : C(I, ℝ)) (t : ℝ) (d n : ℕ) : Polynomial ℝ :=
  ∑ k : Fin (d+1), C (qc f d k) * (q7 t n)^k.val *
    (q7 (-t) n)^(d-k.val)

private theorem qe (f : C(I, ℝ)) (t x : ℝ) (d n : ℕ) :
    (qd f t d n).eval x = ∑ k : Fin (d+1), qc f d k *
      ((q7 t n).eval x)^k.val * ((q7 (-t) n).eval x)^(d-k.val) := by
  simp [qd, eval_finsetSum]

private theorem qf (f : C(I, ℝ)) (t x : ℝ) (d : ℕ) :
    bernsteinApproximation d f (q4 t x) = ∑ k : Fin (d+1), qc f d k *
      (q4 t x : ℝ)^k.val * (q4 (-t) x : ℝ)^(d-k.val) := by
  rw [bernsteinApproximation.apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bernstein_apply, q6]
  simp only [qc, smul_eq_mul]
  ring

private theorem qg (f : C(I, ℝ)) (hf : ∀ u, 0 ≤ f u)
    (t x : ℝ) (d n : ℕ) :
    bernsteinApproximation d f (q4 t x) ≤ (qd f t d n).eval x := by
  rw [qf, qe]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hc : 0 ≤ qc f d k := mul_nonneg (by positivity) (hf _)
  have ht := pow_le_pow_left₀ (q4 t x).property.1 (q8 t x n).1 k.val
  have hmt := pow_le_pow_left₀ (q4 (-t) x).property.1
    (q8 (-t) x n).1 (d-k.val)
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht hc) hmt
    (pow_nonneg (q4 (-t) x).property.1 _)
    (mul_nonneg hc (pow_nonneg (q9 t x n) _))

private theorem qh (f : C(I, ℝ)) (hf : ∀ u, 0 ≤ f u)
    (t : ℝ) (d : ℕ) :
    Tendsto (fun n ↦ ∫ x, (qd f t d n).eval x ∂γ) atTop
      (𝓝 (∫ x, bernsteinApproximation d f (q4 t x) ∂γ)) := by
  let K : ℝ := ∑ k : Fin (d+1), qc f d k
  have hc (k : Fin (d+1)) : 0 ≤ qc f d k := mul_nonneg (by positivity) (hf _)
  refine tendsto_integral_of_dominated_convergence
    (fun x : ℝ ↦ K * (2 * Real.exp |t*x|)^d) (fun n ↦ (q0 _).1) ?_ ?_ ?_
  · have h := integrable_exp_mul_abs
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) ((d : ℝ) * |t|))
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-((d : ℝ) * |t|)))
    have heq (x : ℝ) : K * (2 * Real.exp |t*x|)^d =
        (K * 2^d) * Real.exp (((d : ℝ) * |t|) * |x|) := by
      rw [mul_pow, ← Real.exp_nat_mul, abs_mul, mul_assoc, ← mul_assoc (d : ℝ)]
    simpa only [heq] using h.const_mul (K * 2^d)
  · intro n
    exact ae_of_all _ fun x ↦ by
      rw [qe, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg
          (mul_nonneg (hc k) (pow_nonneg (q9 t x n) _))
          (pow_nonneg (q9 (-t) x n) _))]
      unfold K
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have ht := qa t x n
      have hmt : (q7 (-t) n).eval x ≤ 2 * Real.exp |t*x| := by
        simpa only [neg_mul, abs_neg] using qa (-t) x n
      have heq : (2 * Real.exp |t*x|)^d =
          (2 * Real.exp |t*x|)^k.val * (2 * Real.exp |t*x|)^(d-k.val) := by
        rw [← pow_add, Nat.add_sub_of_le k.is_le]
      rw [heq, ← mul_assoc]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (q9 t x n) ht _) (hc k))
        (pow_le_pow_left₀ (q9 (-t) x n) hmt _)
        (pow_nonneg (q9 (-t) x n) _)
        (mul_nonneg (hc k) (pow_nonneg (by positivity) _))
  · exact ae_of_all _ fun x ↦ by
      simp only [qe, qf]
      exact tendsto_finsetSum _ fun k _ ↦
        (tendsto_const_nhds.mul ((qb t x).pow k.val)).mul
          ((qb (-t) x).pow (d-k.val))

private theorem qi (f : C(I, ℝ)) (t : ℝ) :
    Integrable (fun x ↦ f (q4 t x)) γ := by
  have h : Continuous (fun x ↦ f (q4 t x)) := f.continuous.comp (q5 t)
  exact (integrable_const ‖f‖).mono' h.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ContinuousMap.norm_coe_le_norm f (q4 t x))

private theorem qj (f : C(I, ℝ)) (hf : ∀ u, 0 ≤ f u)
    (t ε : ℝ) (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, (∀ x, f (q4 t x) ≤ p.eval x) ∧
      (∫ x, p.eval x ∂γ) ≤ (∫ x, f (q4 t x) ∂γ) + ε := by
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨d, hd⟩ := Metric.tendsto_atTop.mp (bernsteinApproximation_uniform f) δ hδ
  have hdist (x : ℝ) :
      |bernsteinApproximation d f (q4 t x) - f (q4 t x)| ≤ δ := by
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist (q4 t x)).trans (hd d le_rfl).le
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (qh f hf t d) δ hδ
  refine ⟨qd f t d n + C δ, ?_, ?_⟩
  · intro x
    rw [eval_add, eval_C]
    linarith [(abs_le.mp (hdist x)).1, qg f hf t x d n]
  · have h₁ := hn n le_rfl
    rw [Real.dist_eq] at h₁
    have h₂ :
        (∫ x, bernsteinApproximation d f (q4 t x) ∂γ) ≤
          (∫ x, f (q4 t x) + δ ∂γ) := by
      apply integral_mono (qi _ _) ((qi f t).fun_add (integrable_const δ))
      intro x
      linarith [(abs_le.mp (hdist x)).2]
    simp only [eval_add, eval_C]
    rw [integral_add (q0 _) (integrable_const δ)]
    rw [integral_add (qi f t) (integrable_const δ)] at h₂
    simp only [integral_const, Measure.real, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one, one_smul] at h₂ ⊢
    dsimp only [δ] at h₁ h₂ ⊢
    linarith [(abs_lt.mp h₁).2]

private def qk (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem ql (n : ℕ) : 0 < qk n := by
  unfold qk
  positivity

private theorem qm (n : ℕ) : 1 ≤ qk n := by
  simp [qk]

private theorem qn : Tendsto qk atTop atTop :=
  tendsto_atTop_mono (fun n ↦ by simp [qk]) tendsto_natCast_atTop_atTop

private noncomputable def scale (n : ℕ) : ℝ := (qk n)⁻¹

private theorem qo (n : ℕ) : 0 < scale n := inv_pos.mpr (ql n)

private theorem qp : Tendsto scale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp qn

private noncomputable def ramp (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (1 + qk n * (x-a)))

private noncomputable def qq (a : ℝ) (n : ℕ) : C(I, ℝ) where
  toFun u := ramp a n (qk n * Real.arcsin (2 * (u : ℝ) - 1))
  continuous_toFun := by unfold ramp; fun_prop

private theorem qr (a : ℝ) (n : ℕ) (u : I) :
    0 ≤ qq a n u ∧ qq a n u ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem qs (n : ℕ) (x : ℝ) : |scale n * x| = |x| / qk n := by
  rw [abs_mul, abs_of_pos (qo n), scale, div_eq_mul_inv, mul_comm]

private theorem qt (a x : ℝ) (n : ℕ) (hx : |x| ≤ qk n) :
    qq a n (q4 (scale n) x) = ramp a n x := by
  have h₁ : |scale n * x| ≤ 1 := by
    rw [qs, div_le_iff₀ (ql n), one_mul]
    exact hx
  have h₂ : Real.arcsin (Real.sin (scale n * x)) = scale n * x :=
    Real.arcsin_sin (by linarith [(abs_le.mp h₁).1, Real.pi_gt_three])
      (by linarith [(abs_le.mp h₁).2, Real.pi_gt_three])
  change ramp a n (qk n * Real.arcsin (2 * ((1 + Real.sin (scale n * x)) / 2) - 1)) =
    ramp a n x
  rw [show 2 * ((1 + Real.sin (scale n * x)) / 2) - 1 = Real.sin (scale n * x) by ring, h₂]
  simp only [scale, ← mul_assoc, mul_inv_cancel₀ (ql n).ne', one_mul]

private noncomputable def qu (n : ℕ) : Polynomial ℝ := (C (scale n) * X)^2

private theorem qv (n : ℕ) (x : ℝ) :
    (qu n).eval x = (scale n * x)^2 := by simp [qu]

private theorem qw (n : ℕ) (x : ℝ) (hx : qk n < |x|) :
    1 ≤ (qu n).eval x := by
  have h : 1 ≤ |scale n * x| := by
    rw [qs, le_div_iff₀ (ql n), one_mul]
    exact hx.le
  rw [qv, ← sq_abs]
  nlinarith

private theorem qx (n : ℕ) (x : ℝ) : (qu n).eval x ≤ x^2 := by
  have h : |scale n * x| ≤ |x| := by
    rw [qs, div_le_iff₀ (ql n)]
    exact le_mul_of_one_le_right (abs_nonneg _) (qm n)
  rw [qv, ← sq_abs (scale n * x), ← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

private theorem qy (a x : ℝ) (n : ℕ) :
    OMA.S_mo_47656.halfLineInd a x ≤ qq a n (q4 (scale n) x) + (qu n).eval x := by
  have h₀ := (qr a n (q4 (scale n) x)).1
  rw [OMA.S_mo_47656.halfLineInd]
  by_cases hax : a ≤ x
  · rw [indicator_of_mem (show x ∈ Ici a from hax)]
    by_cases hx : |x| ≤ qk n
    · rw [qt a x n hx]
      have h : 1 ≤ 1 + qk n * (x-a) :=
        le_add_of_nonneg_right (mul_nonneg (ql n).le (sub_nonneg.mpr hax))
      simp only [ramp, min_eq_left h, max_eq_right zero_le_one, qv]
      linarith [sq_nonneg (scale n * x)]
    · linarith [qw n x (lt_of_not_ge hx)]
  · rw [indicator_of_notMem (show x ∉ Ici a from hax)]
    exact add_nonneg h₀ (by rw [qv]; positivity)

private theorem qz (a x : ℝ) :
    Tendsto (fun n ↦ qq a n (q4 (scale n) x)) atTop
      (𝓝 (OMA.S_mo_47656.halfLineInd a x)) := by
  apply tendsto_const_nhds.congr'
  by_cases hax : a ≤ x
  · filter_upwards [qn.eventually_ge_atTop |x|] with n hx
    rw [qt a x n hx, OMA.S_mo_47656.halfLineInd, indicator_of_mem (show x ∈ Ici a from hax)]
    have h : 1 ≤ 1 + qk n * (x-a) :=
      le_add_of_nonneg_right (mul_nonneg (ql n).le (sub_nonneg.mpr hax))
    simp [ramp, min_eq_left h]
  · filter_upwards [qn.eventually_ge_atTop |x|,
      qn.eventually_ge_atTop (1 / (a-x))] with n hx hn
    rw [qt a x n hx, OMA.S_mo_47656.halfLineInd,
      indicator_of_notMem (show x ∉ Ici a from hax)]
    have h : 1 ≤ qk n * (a-x) := (div_le_iff₀ (sub_pos.mpr (lt_of_not_ge hax))).mp hn
    exact (max_eq_left ((min_le_right _ _).trans (by linarith))).symm

private theorem qA (a : ℝ) :
    Tendsto (fun n ↦ ∫ x, (qq a n (q4 (scale n) x) + (qu n).eval x) ∂γ)
      atTop (𝓝 (∫ x, OMA.S_mo_47656.halfLineInd a x ∂γ)) := by
  have hi : Integrable (fun x : ℝ ↦ x^2) γ :=
    (q0 (X^2)).congr (ae_of_all _ fun x ↦ by
      change (X^2 : Polynomial ℝ).eval x = x^2
      rw [eval_pow, eval_X])
  refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ 1 + x^2)
    (fun n ↦ ((qi _ _).fun_add (q0 _)).1)
    ((integrable_const 1).fun_add hi) ?_ ?_
  · intro n
    exact ae_of_all _ fun x ↦ by
      obtain ⟨hl, hu⟩ := qr a n (q4 (scale n) x)
      have hp : 0 ≤ (qu n).eval x := by rw [qv]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg hl hp)]
      exact add_le_add hu (qx n x)
  · exact ae_of_all _ fun x ↦ by
      have h := ((qp.mul_const x).pow 2)
      simpa only [qv, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero]
        using (qz a x).add h

private theorem qB (a : ℝ) :
    ∃ P : ℕ → Polynomial ℝ, (∀ n x, OMA.S_mo_47656.halfLineInd a x ≤ (P n).eval x) ∧
      Tendsto (fun n ↦ ∫ x, (P n).eval x ∂γ) atTop
        (𝓝 (∫ x, OMA.S_mo_47656.halfLineInd a x ∂γ)) := by
  have h (n : ℕ) := qj (qq a n)
    (fun u ↦ (qr a n u).1) (scale n) (scale n) (qo n)
  choose p hp hi using h
  refine ⟨fun n ↦ p n + qu n, ?_, ?_⟩
  · intro n x
    rw [eval_add]
    exact (qy a x n).trans (add_le_add (hp n x) le_rfl)
  · have ht := qA a
    have hu := ht.add qp
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht hu ?_ ?_
    · intro n
      simp only [eval_add]
      exact integral_mono ((qi _ _).fun_add (q0 _))
        ((q0 _).fun_add (q0 _))
        (fun x ↦ add_le_add (hp n x) le_rfl)
    · intro n
      simp only [eval_add]
      rw [integral_add (q0 _) (q0 _),
        integral_add (qi _ _) (q0 _)]
      linarith [hi n]

end Proof_S_mo_47656

theorem OMA.solution : type_of% @OMA.S_mo_47656.main := by
  exact Proof_S_mo_47656.qB

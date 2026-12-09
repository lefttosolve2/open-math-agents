import OMAStatements.S_mo_402738

open OMA.S_mo_402738

noncomputable section

namespace OMA.P_mo_402738

open MeasureTheory

/-- `1 + x² + y²` -/
def w (p : ℝ × ℝ) : ℝ := 1 + p.1 ^ 2 + p.2 ^ 2

lemma w_pos (p : ℝ × ℝ) : 0 < w p := by
  unfold w
  positivity

/-- The conformal exponent `c log (1 + x² + y²)`. -/
def uc (c : ℝ) (p : ℝ × ℝ) : ℝ := c * Real.log (w p)

lemma d1 (c a : ℝ) (ha : 0 ≤ a) :
    deriv (fun t : ℝ => c * Real.log (1 + t ^ 2 + a)) =
      fun t => c * (2 * t / (1 + t ^ 2 + a)) := by
  funext t
  have hpos : 0 < 1 + t ^ 2 + a := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 + a) (2 * t) t := by
    have := ((hasDerivAt_pow 2 t).const_add 1).add_const a
    simpa using this
  exact ((h1.log hpos.ne').const_mul c).deriv

lemma d2 (c a : ℝ) (ha : 0 ≤ a) (t : ℝ) :
    deriv (fun s : ℝ => c * (2 * s / (1 + s ^ 2 + a))) t =
      c * ((2 * (1 + t ^ 2 + a) - 2 * t * (2 * t)) / (1 + t ^ 2 + a) ^ 2) := by
  have hpos : 0 < 1 + t ^ 2 + a := by positivity
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 + a) (2 * t) t := by
    have := ((hasDerivAt_pow 2 t).const_add 1).add_const a
    simpa using this
  have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  exact ((h2.div h1 hpos.ne').const_mul c).deriv

lemma lap_uc (c : ℝ) (p : ℝ × ℝ) : lap (uc c) p = c * 4 / (w p) ^ 2 := by
  have e1 : (fun t => uc c (t, p.2)) = fun t : ℝ => c * Real.log (1 + t ^ 2 + p.2 ^ 2) := by
    funext t
    rfl
  have e2 : (fun t => uc c (p.1, t)) = fun t : ℝ => c * Real.log (1 + t ^ 2 + p.1 ^ 2) := by
    funext t
    simp only [uc, w]
    ring_nf
  unfold lap
  rw [e1, e2, d1 c _ (sq_nonneg _), d1 c _ (sq_nonneg _), d2 c _ (sq_nonneg _),
    d2 c _ (sq_nonneg _)]
  have hw : w p = 1 + p.1 ^ 2 + p.2 ^ 2 := rfl
  have hp1 : (0 : ℝ) < 1 + p.1 ^ 2 + p.2 ^ 2 := by positivity
  have hp2 : (0 : ℝ) < 1 + p.2 ^ 2 + p.1 ^ 2 := by positivity
  rw [hw, show (1 : ℝ) + p.2 ^ 2 + p.1 ^ 2 = 1 + p.1 ^ 2 + p.2 ^ 2 by ring]
  field_simp
  ring

lemma integrand_eq (c : ℝ) (p : ℝ × ℝ) :
    gaussCurv (uc c) p * Real.exp (2 * uc c p) = -c * (4 / (w p) ^ 2) := by
  unfold gaussCurv
  rw [lap_uc]
  have : Real.exp (-2 * uc c p) * Real.exp (2 * uc c p) = 1 := by
    rw [← Real.exp_add]
    simp
  have hw := (w_pos p).ne'
  calc -Real.exp (-2 * uc c p) * (c * 4 / w p ^ 2) * Real.exp (2 * uc c p)
      = -(Real.exp (-2 * uc c p) * Real.exp (2 * uc c p)) * (c * 4 / w p ^ 2) := by ring
    _ = -c * (4 / w p ^ 2) := by
      rw [this]
      ring

lemma integrable_f : Integrable (fun p : ℝ × ℝ => 4 / (w p) ^ 2) := by
  have hprod : Integrable (fun z : ℝ × ℝ => (1 + z.1 ^ 2)⁻¹ * (1 + z.2 ^ 2)⁻¹)
      ((volume : Measure ℝ).prod volume) :=
    integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
  rw [← Measure.volume_eq_prod] at hprod
  refine (hprod.const_mul 4).mono' ?_ ?_
  · have : Continuous (fun p : ℝ × ℝ => 4 / (w p) ^ 2) := by
      refine continuous_const.div ((by unfold w; fun_prop : Continuous w).pow 2) ?_
      intro p
      exact pow_ne_zero 2 (w_pos p).ne'
    exact this.aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun p => ?_)
    have hw := w_pos p
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : (0 : ℝ) < 1 + p.1 ^ 2 := by positivity
    have h2 : (0 : ℝ) < 1 + p.2 ^ 2 := by positivity
    rw [show 4 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) = 4 / ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)) by
      field_simp]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    unfold w
    nlinarith [sq_nonneg p.1, sq_nonneg p.2, mul_nonneg (sq_nonneg p.1) (sq_nonneg p.2)]

lemma integral_pos (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    0 < ∫ p in U, 4 / (w p) ^ 2 := by
  rw [integral_pos_iff_support_of_nonneg (fun p => by have := w_pos p; positivity)
    integrable_f.integrableOn]
  have hsupp : Function.support (fun p : ℝ × ℝ => 4 / (w p) ^ 2) = Set.univ := by
    ext p
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    have := w_pos p
    positivity
  rw [hsupp, Measure.restrict_apply_univ]
  exact hU.measure_pos volume hne

lemma analytic_uc (c : ℝ) : AnalyticOnNhd ℝ (uc c) Set.univ := by
  intro p _
  have hpoly : AnalyticAt ℝ w p :=
    (analyticAt_const.add ((analyticAt_fst).pow 2)).add ((analyticAt_snd).pow 2)
  exact analyticAt_const.mul ((analyticAt_log (w_pos p)).comp hpoly)

end OMA.P_mo_402738

end

open OMA.P_mo_402738 in
theorem OMA.solution : type_of% @OMA.S_mo_402738.main := by
  intro U hU hne lam
  set I := ∫ p in U, 4 / (w p) ^ 2 with hI
  have hIpos : 0 < I := integral_pos U hU hne
  refine ⟨uc (-lam / I), fun p _ => analytic_uc _ p (Set.mem_univ p), ?_, ?_⟩
  · have : (fun p => gaussCurv (uc (-lam / I)) p * Real.exp (2 * uc (-lam / I) p)) =
        fun p => -(-lam / I) * (4 / (w p) ^ 2) := by
      funext p
      exact integrand_eq _ p
    rw [this]
    exact (integrable_f.const_mul _).integrableOn
  · have : (fun p => gaussCurv (uc (-lam / I)) p * Real.exp (2 * uc (-lam / I) p)) =
        fun p => -(-lam / I) * (4 / (w p) ^ 2) := by
      funext p
      exact integrand_eq _ p
    rw [this, MeasureTheory.integral_const_mul, ← hI]
    field_simp

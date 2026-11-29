import OMAStatements.S_mo_338817

open MeasureTheory Set OMA.S_mo_338817

theorem OMA.solution : type_of% @OMA.S_mo_338817.main := by
  intro x m τ σ ν hτ hσ hν
  dsimp only
  set s := Real.sqrt ν * σ
  set a := s^2 / (2*τ^2)
  set p := (ν+1)/2
  set b := s*(m-x)/τ^2
  have ha : 0 < a := by dsimp [a, s]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hc : Continuous (weight a p) := by
    unfold weight
    fun_prop (disch := intros; positivity)
  have hpos (y : ℝ) : 0 < weight a p y := by unfold weight; positivity
  have hle (y : ℝ) : weight a p y ≤ Real.exp (-a*y^2) := by
    unfold weight
    apply mul_le_of_le_one_right (Real.exp_pos _).le
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg y]) (by linarith)
  have ex (q : ℝ) : HasSum (fun n : ℕ => q^n / n.factorial) (Real.exp q) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp q
  have gauss (r : ℕ) (c : ℝ) (hc' : 0 < c) :
      Integrable (fun y : ℝ => |y^r| * Real.exp (-c*y^2)) := by
    have hi := integrable_rpow_mul_exp_neg_mul_sq hc' (s := (r:ℝ)) (by have := (Nat.cast_nonneg r : 0 ≤ (r : ℝ)); linarith)
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using hi.norm
  have momentInt (r : ℕ) : Integrable (fun y : ℝ => y^r * weight a p y) := by
    refine (gauss r a ha).mono' ((continuous_id.pow r).mul hc).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun y => by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos y)]
      exact mul_le_mul_of_nonneg_left (hle y) (abs_nonneg _)
  have moment (r : ℕ) : (∫ y : ℝ, y^r * weight a p y) = coefficient a p r := by
    let f (y : ℝ) := y^r * weight a p y
    have hswap := integral_comp_neg_Ioi (0:ℝ) f
    have hs (y : ℝ) : f (-y) = (-1 : ℝ)^r * f y := by
      simp only [f, weight, neg_sq]
      rw [show (-y)^r = (-1 : ℝ)^r * y^r by rw [← mul_pow, neg_one_mul]]
      ring
    simp only [hs, integral_const_mul, neg_zero] at hswap
    have split := intervalIntegral.integral_Iic_add_Ioi (b := 0)
      (f := f) (momentInt r).integrableOn (momentInt r).integrableOn
    change (∫ y, f y) = _
    rw [← split, ← hswap]
    unfold coefficient scaledU
    simp only [show 2 * (((r:ℝ)+1)/2) - 1 = r by ring,
      show (((r:ℝ)+1)/2 + 1 - p) - ((r:ℝ)+1)/2 - 1 = -p by ring, Real.rpow_natCast]
    have hfun : (fun y : ℝ => y^r * Real.exp (-a*y^2) * (1+y^2)^(-p)) = f := by
      funext y; simp [f, weight, mul_assoc]
    rw [hfun]
    ring
  have envelope (r : ℕ) : Integrable (fun y : ℝ => |y^r * weight a p y| * Real.exp |b*y|) := by
    refine ((gauss r (a/2) (by positivity)).mul_const (Real.exp (b^2/(2*a)))).mono'
      ((((continuous_id.pow r).mul hc).abs.mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).abs))).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |y^r * weight a p y| * _),
      abs_mul, abs_of_pos (hpos y)]
    have hy : |b*y| ≤ (a/2)*y^2 + b^2/(2*a) := by
      rw [abs_le]
      constructor <;> field_simp [ha.ne'] <;> nlinarith [sq_nonneg (a*y-b), sq_nonneg (a*y+b)]
    calc
      _ ≤ |y^r| * Real.exp (-a*y^2) * Real.exp |b*y| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle y) (abs_nonneg _)) (Real.exp_pos _).le
      _ = |y^r| * Real.exp (-a*y^2+|b*y|) := by rw [Real.exp_add]; ring
      _ ≤ |y^r| * Real.exp (-(a/2)*y^2+b^2/(2*a)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)
      _ = _ := by rw [Real.exp_add]; ring
  let D (y : ℝ) := weight a p y * Real.exp (b*y)
  have kernelInt : Integrable D := by
    refine (envelope 0).mono' (hc.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
    filter_upwards with y
    simp only [D, Real.norm_eq_abs, abs_mul, abs_of_pos (hpos y), abs_of_pos (Real.exp_pos _),
      pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simpa only [abs_mul] using le_abs_self (b*y))) (hpos y).le
  have series (r : ℕ) : HasSum (terms a p b r) (∫ y : ℝ, y^r * D y) := by
    let F (n : ℕ) (y : ℝ) := (y^r * weight a p y) * ((b*y)^n / n.factorial)
    let B (n : ℕ) (y : ℝ) := |y^r * weight a p y| * (|b*y|^n / n.factorial)
    have hB (y : ℝ) := (ex |b*y|).mul_left |y^r * weight a p y|
    have hseries : HasSum (fun n => ∫ y, F n y) (∫ y : ℝ, y^r * D y) := by
      apply hasSum_integral_of_dominated_convergence B
      · intro n
        exact (((continuous_id.pow r).mul hc).mul
          (((continuous_const.mul continuous_id).pow n).div_const _)).aestronglyMeasurable
      · intro n; filter_upwards with y
        simp [F, B, Real.norm_eq_abs, abs_mul, abs_div, abs_pow]
      · exact Filter.Eventually.of_forall fun y => (hB y).summable
      · simpa only [B, (hB _).tsum_eq] using envelope r
      · filter_upwards with y
        simpa only [F, D, mul_assoc] using (ex (b*y)).mul_left (y^r * weight a p y)
    apply hseries.congr_fun
    intro n
    have hF : F n = fun y : ℝ => (b^n / n.factorial) * (y^(r+n) * weight a p y) := by
      funext y; simp only [F, mul_pow, pow_add]; ring
    rw [hF, integral_const_mul, moment]
    rfl
  have hD : 0 < ∫ y, D y := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := 0)
      (hc.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))) kernelInt
    · intro y; exact mul_nonneg (hpos y).le (Real.exp_pos _).le
    · exact (mul_pos (hpos 0) (Real.exp_pos _)).ne'
  refine ⟨hD, (series 0).summable, (series 1).summable, ?_⟩
  simp only [(series 0).tsum_eq, (series 1).tsum_eq, pow_zero, one_mul, pow_one, D]

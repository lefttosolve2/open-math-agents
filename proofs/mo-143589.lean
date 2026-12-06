import OMAStatements.S_mo_143589

open Set Filter Topology Polynomial MeasureTheory ProbabilityTheory
open OMA.S_mo_143589

namespace OMA.BetaGammaComparison

private def rising (z : ℝ) (s : ℕ) : ℝ :=
  ∏ i ∈ Finset.range s, (z + i)

private noncomputable def betaTail (z : ℝ) (s : ℕ) (x : ℝ) : ℝ :=
  (1 - x) ^ z * ∑ j ∈ Finset.range s, rising z j / (j.factorial : ℝ) * x ^ j

private theorem rising_succ (z : ℝ) (s : ℕ) :
    rising z (s + 1) = rising z s * (z + s) :=
  Finset.prod_range_succ _ _

private theorem gamma_add_nat (z : ℝ) (hz : 0 < z) (s : ℕ) :
    Real.Gamma (z + (s : ℝ)) = rising z s * Real.Gamma z := by
  induction s with
  | zero => simp [rising]
  | succ s ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity : z + (s : ℝ) ≠ 0), ih, rising_succ]
    ring

private theorem beta_normalizer (z : ℝ) (hz : 0 < z) (s : ℕ) :
    1 / beta ((s : ℝ) + 1) z = rising z (s + 1) / (s.factorial : ℝ) := by
  have h := gamma_add_nat z hz (s + 1)
  push_cast at h
  have hΓ := (Real.Gamma_pos_of_pos hz).ne'
  simp only [beta, Real.Gamma_nat_eq_factorial, add_comm ((s : ℝ) + 1) z,
    h, one_div_div]
  field_simp

private theorem hasDerivAt_one_sub_rpow (z x : ℝ) (hx : x < 1) :
    HasDerivAt (fun t : ℝ => (1 - t) ^ z) (-z * (1 - x) ^ (z - 1)) x := by
  have h := ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).rpow_const
    (p := z) (Or.inl (sub_pos.mpr hx).ne')
  exact h.congr_deriv (by simp only [id_eq]; ring)

/-- At fixed second shape the derivative of the beta tail telescopes.
The coefficient of each added term cancels the previous derivative. -/
private theorem betaTail_deriv (z : ℝ) (s : ℕ) (x : ℝ) (hx : x < 1) :
    HasDerivAt (betaTail z (s + 1))
      (-(rising z (s + 1) / (s.factorial : ℝ)) * x ^ s * (1 - x) ^ (z - 1)) x := by
  induction s with
  | zero =>
    have hfun : betaTail z (0 + 1) = fun t : ℝ => (1 - t) ^ z := by
      funext t
      simp [betaTail, rising]
    rw [hfun]
    simpa [rising] using hasDerivAt_one_sub_rpow z x hx
  | succ s ih =>
    let c := rising z (s + 1) / ((s + 1).factorial : ℝ)
    have hc : ((s : ℝ) + 1) * c = rising z (s + 1) / (s.factorial : ℝ) := by
      dsimp [c]
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have hpow : HasDerivAt (fun t : ℝ => t ^ (s + 1)) (((s : ℝ) + 1) * x ^ s) x := by
      simpa only [Nat.cast_succ, Nat.add_sub_cancel, id_eq, mul_one] using
        (show HasDerivAt (fun t : ℝ => t ^ (s + 1)) _ x from (hasDerivAt_id x).pow (s + 1))
    have ht := ((hasDerivAt_one_sub_rpow z x hx).fun_mul (hpow.const_mul c))
    have hfun : betaTail z (s + 1 + 1) =
        fun t : ℝ => betaTail z (s + 1) t + (1 - t) ^ z * (c * t ^ (s + 1)) := by
      funext t
      simp only [betaTail, Finset.sum_range_succ (n := s + 1), mul_add, c]
    rw [hfun]
    have hnext : rising z (s + 1 + 1) / ((s + 1).factorial : ℝ) =
        (z + ((s : ℝ) + 1)) * c := by
      rw [rising_succ z (s + 1), Nat.cast_succ]
      dsimp [c]
      ring
    have hbase : (1 - x) ^ z = (1 - x) ^ (z - 1) * (1 - x) := by
      rw [Real.rpow_sub_one (sub_pos.mpr hx).ne', div_mul_cancel₀ _ (sub_pos.mpr hx).ne']
    rw [← hc] at ih
    refine (ih.fun_add ht).congr_deriv ?_
    rw [hnext, hbase, pow_succ x s]
    ring

private theorem betaTail_zero (z : ℝ) (s : ℕ) : betaTail z (s + 1) 0 = 1 := by
  simp only [betaTail, sub_zero, Real.one_rpow, one_mul]
  rw [Finset.sum_eq_single 0]
  · simp [rising]
  · intro j _ hj
    simp [zero_pow hj]
  · simp

private theorem beta_integral (z p : ℝ) (hz : 0 < z) (hp : 0 < p) (hp' : p < 1) (s : ℕ) :
    (∫ x in (0 : ℝ)..p, betaPDFReal ((s : ℝ) + 1) z x) = 1 - betaTail z (s + 1) p := by
  let f := fun x : ℝ => (rising z (s + 1) / (s.factorial : ℝ)) * x ^ s *
    (1 - x) ^ (z - 1)
  have heq : EqOn (betaPDFReal ((s : ℝ) + 1) z) f (Ioo 0 p) := by
    intro x hx
    rw [betaPDFReal, if_pos ⟨hx.1, hx.2.trans hp'⟩, beta_normalizer z hz s]
    have hc : (s : ℝ) + 1 - 1 = s := by ring
    rw [hc, Real.rpow_natCast]
  rw [intervalIntegral.integral_congr_Ioo_of_le hp.le heq]
  have hTail : ContinuousOn (betaTail z (s + 1)) (Icc 0 p) := by
    intro x hx
    exact (betaTail_deriv z s x (hx.2.trans_lt hp')).continuousAt.continuousWithinAt
  have hf : ContinuousOn f (Icc 0 p) := by
    dsimp [f]
    refine (continuousOn_const.mul (continuousOn_id.pow s)).mul ?_
    exact (continuousOn_const.sub continuousOn_id).rpow_const
      (fun x hx => Or.inl (sub_pos.mpr (hx.2.trans_lt hp')).ne')
  convert intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.le
    (f := fun x => -betaTail z (s + 1) x) (f' := f) hTail.neg
    (fun x hx => ?_) (hf.intervalIntegrable_of_Icc hp.le) using 1
  · rw [betaTail_zero]
    ring
  · simpa only [f, neg_mul, neg_neg] using (betaTail_deriv z s x (hx.2.trans hp')).fun_neg

private theorem tailPoly_eval (r : ℕ) (a b p : ℝ) :
    (tailPoly r a b).eval p = ∑ j ∈ Finset.range r,
      (∏ i ∈ Finset.range j, (a + ((i : ℝ) - b) * p)) / (j.factorial : ℝ) := by
  simp only [tailPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, one_div_mul_eq_div,
    mul_comm]

/-- Substituting the moving second shape into a fixed-shape beta tail cancels the powers of
`p` in each rising factorial. -/
private theorem betaTail_eq (r : ℕ) (a b p : ℝ) (hp : p ≠ 0) :
    betaTail (a / p - b) r p = (1 - p) ^ (a / p - b) * (tailPoly r a b).eval p := by
  rw [betaTail, tailPoly_eval]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [rising, ← show (∏ _i ∈ Finset.range j, p) = p ^ j by simp]
  rw [div_mul_eq_mul_div, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  field_simp [hp]
  ring

private theorem tailPoly_zero (r : ℕ) (a b : ℝ) :
    (tailPoly r a b).eval 0 = ∑ j ∈ Finset.range r, a ^ j / (j.factorial : ℝ) := by
  simp [tailPoly_eval]

private theorem tailPoly_pos (r : ℕ) (hr : 0 < r) (a b p : ℝ)
    (hp : 0 ≤ p) (h : 0 < a - b * p) : 0 < (tailPoly r a b).eval p := by
  rw [tailPoly_eval]
  apply Finset.sum_pos'
  · intro j _
    apply div_nonneg
    · apply Finset.prod_nonneg
      intro i _
      have hi : 0 ≤ (i : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
      linarith
    · positivity
  · exact ⟨0, Finset.mem_range.mpr hr, by simp⟩

private theorem poissonCDF_deriv (a : ℝ) (r : ℕ) :
    HasDerivAt (fun t => poissonCDF t r)
      (-(a ^ r / (r.factorial : ℝ)) * Real.exp (-a)) a := by
  have hExp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-a)) a := by
    simpa using ((hasDerivAt_id a).neg).exp
  induction r with
  | zero => simpa [poissonCDF] using hExp
  | succ r ih =>
    have hpow : HasDerivAt (fun t : ℝ => t ^ (r + 1)) (((r : ℝ) + 1) * a ^ r) a := by
      simpa only [Nat.cast_succ, Nat.add_sub_cancel, id_eq, mul_one] using
        (show HasDerivAt (fun t : ℝ => t ^ (r + 1)) _ a from (hasDerivAt_id a).pow (r + 1))
    have hterm := hExp.fun_mul (hpow.div_const ((r + 1).factorial : ℝ))
    have hfun : (fun t => poissonCDF t (r + 1)) =
        fun t : ℝ => poissonCDF t r +
          Real.exp (-t) * (t ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
      funext t
      simp only [poissonCDF, Finset.sum_range_succ (n := r + 1), mul_add]
    rw [hfun]
    refine (ih.fun_add hterm).congr_deriv ?_
    rw [show ((r : ℝ) + 1) * a ^ r / ((r + 1).factorial : ℝ) =
        a ^ r / (r.factorial : ℝ) by
      rw [Nat.factorial_succ]; push_cast; field_simp]
    ring

private theorem poissonCDF_zero (r : ℕ) : poissonCDF 0 r = 1 := by
  simp only [poissonCDF, neg_zero, Real.exp_zero, one_mul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

private theorem poissonCDF_lt_one (a : ℝ) (ha : 0 < a) (r : ℕ) :
    poissonCDF a r < 1 := by
  have hanti : StrictAntiOn (fun t => poissonCDF t r) (Icc 0 a) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 a)
      (fun x _ => (poissonCDF_deriv x r).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(poissonCDF_deriv x r).deriv]
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (pow_pos hx.1 _) (by positivity)))
          (Real.exp_pos _))
  have h := hanti (show (0 : ℝ) ∈ Icc 0 a from ⟨le_rfl, ha.le⟩)
    (show a ∈ Icc 0 a from ⟨ha.le, le_rfl⟩) ha
  simpa only [poissonCDF_zero] using h

private theorem gamma_integral (a : ℝ) (ha : 0 < a) (s : ℕ) :
    (∫ x in (0 : ℝ)..a, gammaPDFReal ((s : ℝ) + 1) 1 x) = 1 - poissonCDF a s := by
  let f := fun x : ℝ => x ^ s / (s.factorial : ℝ) * Real.exp (-x)
  have heq : EqOn (gammaPDFReal ((s : ℝ) + 1) 1) f (Ioo 0 a) := by
    intro x hx
    simp only [gammaPDFReal, if_pos (show 0 ≤ x from hx.1.le), Real.one_rpow, one_mul,
      Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast, f]
    ring
  rw [intervalIntegral.integral_congr_Ioo_of_le ha.le heq]
  have hcont : Continuous fun x => poissonCDF x s :=
    continuous_iff_continuousAt.mpr fun x => (poissonCDF_deriv x s).continuousAt
  have hf : Continuous f := by dsimp [f]; fun_prop
  convert intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le
    (f := fun x => -poissonCDF x s) (f' := f) hcont.neg.continuousOn
    (fun x _ => ?_) (hf.intervalIntegrable _ _) using 1
  · rw [poissonCDF_zero]
    ring
  · simpa only [f, neg_mul, neg_neg] using (poissonCDF_deriv x s).fun_neg

private theorem tailPoly_at_ratio (r : ℕ) (hr : 0 < r) (a b : ℝ) (hb : b ≠ 0) :
    (tailPoly r a b).eval (a / b) = 1 := by
  rw [tailPoly_eval, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    have hz : ∃ i ∈ Finset.range j, a + ((i : ℝ) - b) * (a / b) = 0 := by
      refine ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hj), ?_⟩
      simp only [Nat.cast_zero, zero_sub]
      field_simp
      ring
    obtain ⟨i, hi, hz⟩ := hz
    rw [Finset.prod_eq_zero hi hz, zero_div]
  · simp [hr]

private noncomputable def endpoint (a b : ℝ) : ℝ := min 1 (a / b)
private noncomputable def tail (Q : ℝ[X]) (a b p : ℝ) : ℝ := (1 - p) ^ (a / p - b) * Q.eval p
private noncomputable def station (Q : ℝ[X]) (a b p : ℝ) : ℝ :=
  p ^ 2 * Q.derivative.eval p / Q.eval p - a * Real.log (1 - p) +
    (b * p ^ 2 - a * p) / (1 - p)

private theorem endpoint_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < endpoint a b :=
  lt_min (by norm_num) (div_pos ha hb)

private theorem less_one {a b p : ℝ} (hp : p ∈ Ioo 0 (endpoint a b)) : p < 1 :=
  hp.2.trans_le (min_le_left _ _)

private theorem positive_denominator {a b p : ℝ} (hb : 0 < b)
    (hp : p ∈ Ioo 0 (endpoint a b)) : 0 < a - b * p := by
  have h := (lt_div_iff₀ hb).mp (hp.2.trans_le (min_le_right _ _))
  linarith

private theorem left_limit (Q : ℝ[X]) (a b : ℝ) :
    Tendsto (tail Q a b) (𝓝[>] 0) (𝓝 (Real.exp (-a) * Q.eval 0)) := by
  have hsub : HasDerivAt (fun p : ℝ => 1 - p) (-1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 0)
  have hlog : HasDerivAt (fun p : ℝ => Real.log (1 - p)) (-1) 0 := by
    simpa using hsub.log (by norm_num)
  have hquot : Tendsto (fun p : ℝ => Real.log (1 - p) / p) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa [div_eq_mul_inv, mul_comm] using hlog.tendsto_slope_zero_right
  have hlin : Tendsto (fun p : ℝ => a - b * p) (𝓝[>] 0) (𝓝 a) := by
    have h : Continuous (fun p : ℝ => a - b * p) := by fun_prop
    simpa using (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hExp : Tendsto (fun p : ℝ => Real.exp ((a - b * p) * (Real.log (1 - p) / p)))
      (𝓝[>] 0) (𝓝 (Real.exp (-a))) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp (hlin.mul hquot)
  apply (hExp.mul (Q.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
  unfold tail
  rw [Real.rpow_def_of_pos (sub_pos.mpr hp.2)]
  congr 2
  field_simp [hp.1.ne']

/-- At the upper endpoint the tail tends to zero if the second shape stays positive. It tends
to one when the second shape tends to zero, including the case `a = b` where the base also
vanishes. -/
private theorem right_limit (r : ℕ) (hr : 0 < r) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (tail (tailPoly r a b) a b) (𝓝[<] endpoint a b)
      (𝓝 (if b < a then 0 else 1)) := by
  let Q := tailPoly r a b
  let u := endpoint a b
  have hu : 0 < u := endpoint_pos ha hb
  have hEx : ContinuousAt (fun p : ℝ => a / p - b) u :=
    (continuousAt_const.div continuousAt_id hu.ne').sub continuousAt_const
  have hbase : Continuous (fun p : ℝ => 1 - p) := by fun_prop
  have hpow (hz : 1 - u ≠ 0 ∨ 0 < a / u - b) :
      Tendsto (fun p : ℝ => (1 - p) ^ (a / p - b)) (𝓝 u) (𝓝 ((1 - u) ^ (a / u - b))) :=
    (Real.continuousAt_rpow (1 - u, a / u - b) hz).tendsto.comp
      (hbase.continuousAt.tendsto.prodMk_nhds hEx.tendsto)
  have hpowQ (hz : 1 - u ≠ 0 ∨ 0 < a / u - b) :
      Tendsto (tail Q a b) (𝓝[<] u) (𝓝 (tail Q a b u)) :=
    ((hpow hz).mul Q.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  by_cases hab : b < a
  · have hu1 : u = 1 := min_eq_left ((le_div_iff₀ hb).mpr (by simpa using hab.le))
    have hz : 0 < a / u - b := by rw [hu1, div_one]; exact sub_pos.mpr hab
    convert hpowQ (Or.inr hz) using 1
    rw [if_pos hab, tail, show 1 - u = 0 by rw [hu1, sub_self], Real.zero_rpow hz.ne', zero_mul]
  · by_cases hlt : a < b
    · have hU : u = a / b := min_eq_right ((div_lt_iff₀ hb).mpr (by simpa using hlt)).le
      have hu1 : u < 1 := by rw [hU]; exact (div_lt_iff₀ hb).mpr (by simpa using hlt)
      have hz : a / u - b = 0 := by
        rw [hU]
        field_simp [ha.ne']
        ring
      convert hpowQ (Or.inl (sub_pos.mpr hu1).ne') using 1
      rw [if_neg hab, tail, hz, Real.rpow_zero, one_mul, hU, tailPoly_at_ratio r hr a b hb.ne']
    · have hEq : a = b := le_antisymm (le_of_not_gt hab) (le_of_not_gt hlt)
      subst b
      have hu1 : u = 1 := by simp [u, endpoint, ha.ne']
      have hto :
          Tendsto (fun p : ℝ => 1 - p) (𝓝[<] u) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa [hu1] using (hbase.continuousAt (x := u)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [eventually_mem_nhdsWithin (a := u) (s := Iio u)] with p hp
          exact sub_pos.mpr (hp.trans_le hu1.le)
      have hlog : Tendsto (fun p : ℝ => (1 - p) * Real.log (1 - p)) (𝓝[<] u) (𝓝 0) := by
        simpa [Function.comp_def, Real.rpow_one, mul_comm] using
          (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).comp hto
      have hquot : Tendsto (fun p : ℝ => a / p) (𝓝[<] u) (𝓝 a) := by
        have hC : ContinuousAt (fun p : ℝ => a / p) u :=
          continuousAt_const.div continuousAt_id hu.ne'
        simpa only [hu1, div_one] using
          hC.tendsto.mono_left (show 𝓝[<] u ≤ 𝓝 u from nhdsWithin_le_nhds)
      have hExp : Tendsto (fun p : ℝ => Real.exp ((a / p) * ((1 - p) * Real.log (1 - p))))
          (𝓝[<] u) (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp (hquot.mul hlog)
      have hQ : Q.eval u = 1 := by
        have hU : u = a / a := by simp [hu1, ha.ne']
        rw [hU, tailPoly_at_ratio r hr a a ha.ne']
      rw [if_neg (lt_irrefl a)]
      have hfin := hExp.mul (Q.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun p => Q.eval p) (𝓝[<] u) (𝓝 (Q.eval u)))
      rw [hQ, mul_one] at hfin
      apply hfin.congr'
      filter_upwards [Ioo_mem_nhdsLT hu] with p hp
      rw [tail, Real.rpow_def_of_pos (sub_pos.mpr (hp.2.trans_le hu1.le))]
      congr 2
      field_simp [hp.1.ne']

private theorem station_at_zero (Q : ℝ[X]) (a b : ℝ) (hQ : Q.eval 0 ≠ 0) :
    Tendsto (station Q a b) (𝓝[>] 0) (𝓝 0) := by
  have hbase : ContinuousAt (fun p : ℝ => 1 - p) 0 := by fun_prop
  have hrat :
      ContinuousAt (fun p : ℝ => p ^ 2 * Q.derivative.eval p / Q.eval p) 0 :=
    (continuousAt_id.pow 2 |>.mul Q.derivative.continuous.continuousAt).div
      Q.continuous.continuousAt hQ
  have hrat' : ContinuousAt (fun p : ℝ => (b * p ^ 2 - a * p) / (1 - p)) 0 := by
    exact (by fun_prop : ContinuousAt (fun p : ℝ => b * p ^ 2 - a * p) 0).div hbase (by norm_num)
  have h : ContinuousAt (station Q a b) 0 :=
    (hrat.sub ((hbase.log (by norm_num)).const_mul a)).add hrat'
  simpa [station] using h.tendsto.mono_left nhdsWithin_le_nhds

private theorem tail_deriv (Q : ℝ[X]) (a b p : ℝ) (hu : p ∈ Ioo 0 (endpoint a b))
    (hQ : Q.eval p ≠ 0) :
    HasDerivAt (tail Q a b) (tail Q a b p * station Q a b p / p ^ 2) p := by
  have hp := hu.1.ne'
  have h1 := (sub_pos.mpr (less_one hu)).ne'
  have hy : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
  have hz : HasDerivAt (fun x : ℝ => a / x - b) (-a / p ^ 2) p := by
    exact (((hasDerivAt_const p a).fun_div (hasDerivAt_id p) hp).fun_sub
      (hasDerivAt_const p b)).congr_deriv (by simp)
  have hexp := ((hz.fun_mul (hy.log h1)).exp).fun_mul (Q.hasDerivAt p)
  have heq : tail Q a b =ᶠ[𝓝 p]
      (fun x : ℝ => Real.exp ((a / x - b) * Real.log (1 - x)) * Q.eval x) := by
    filter_upwards [Iio_mem_nhds (less_one hu)] with x hx
    simp only [tail, Real.rpow_def_of_pos (sub_pos.mpr (show x < 1 from hx))]
    rw [mul_comm (Real.log (1 - x))]
  refine (hexp.congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp [tail, station]
  rw [Real.rpow_def_of_pos (sub_pos.mpr (less_one hu))]
  field_simp [h1, hp, hQ]
  ring

/-- One derivative removes the logarithm from the stationary equation. -/
private theorem station_deriv (Q : ℝ[X]) (a b : ℝ) :
    ∃ (R D : ℝ[X]), ∀ p ∈ Ioo 0 (endpoint a b), Q.eval p ≠ 0 →
      D.eval p ≠ 0 ∧ HasDerivAt (station Q a b) (R.eval p / (D.eval p) ^ 2) p := by
  let D : ℝ[X] := (1 - X) * Q
  let P : ℝ[X] := X ^ 2 * Q.derivative * (1 - X) + (C b * X ^ 2 - C a * X) * Q
  let R : ℝ[X] := P.derivative * D - P * D.derivative + C a * (1 - X) * Q ^ 2
  refine ⟨R, D, fun p hp hQ => ?_⟩
  have hp1 := (sub_pos.mpr (less_one hp)).ne'
  have hD : D.eval p ≠ 0 := by simpa [D] using mul_ne_zero hp1 hQ
  refine ⟨hD, ?_⟩
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
  have heq : station Q a b =ᶠ[𝓝 p]
      (fun x => P.eval x / D.eval x - a * Real.log (1 - x)) := by
    have hc : ∀ᶠ x in 𝓝 p, Q.eval x ≠ 0 :=
      Q.continuous.continuousAt.eventually_ne hQ
    filter_upwards [Iio_mem_nhds (less_one hp), hc] with x hx hc
    simp only [station, P, D, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_C]
    field_simp [(sub_pos.mpr (show x < 1 from hx)).ne', hc]
    ring
  have hder := ((P.hasDerivAt p).fun_div (D.hasDerivAt p) hD).fun_sub ((hsub.log hp1).const_mul a)
  refine (hder.congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [R, D, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_C]
  field_simp [hp1, hQ]
  ring

private theorem finite_stationary (Q : ℝ[X]) (a b L U : ℝ) (hu : 0 < endpoint a b)
    (hQ0 : Q.eval 0 ≠ 0) (hQ : ∀ p ∈ Ioo 0 (endpoint a b), 0 < Q.eval p)
    (hL : Tendsto (tail Q a b) (𝓝[>] 0) (𝓝 L))
    (hU : Tendsto (tail Q a b) (𝓝[<] endpoint a b) (𝓝 U)) (hLU : L ≠ U) :
    (criticalPoints Q a b).Finite := by
  let I := Ioo 0 (endpoint a b)
  obtain ⟨R, D, hD⟩ := station_deriv Q a b
  have hDs (p : ℝ) (hp : p ∈ I) :=
    (hD p hp (hQ p hp).ne').2
  have hTs (p : ℝ) (hp : p ∈ I) := tail_deriv Q a b p hp (hQ p hp).ne'
  have hR : R ≠ 0 := by
    intro hzero
    obtain ⟨c, hc⟩ := (isOpen_Ioo : IsOpen I).exists_is_const_of_deriv_eq_zero
      (convex_Ioo (𝕜 := ℝ) 0 (endpoint a b)).isPreconnected
      (fun p hp => (hDs p hp).differentiableAt.differentiableWithinAt) (fun p hp => by
        rw [(hDs p hp).deriv, hzero, eval_zero, zero_div, Pi.zero_apply])
    have hconst₀ : Tendsto (station Q a b) (𝓝[>] 0) (𝓝 c) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT hu] with p hp using (hc p hp).symm
    have hc0 : c = 0 := tendsto_nhds_unique hconst₀ (station_at_zero Q a b hQ0)
    obtain ⟨d, hd⟩ := (isOpen_Ioo : IsOpen I).exists_is_const_of_deriv_eq_zero
      (convex_Ioo (𝕜 := ℝ) 0 (endpoint a b)).isPreconnected
      (fun p hp => (hTs p hp).differentiableAt.differentiableWithinAt) (fun p hp => by
        rw [(hTs p hp).deriv, hc p hp, hc0, mul_zero, zero_div, Pi.zero_apply])
    have hd' (l : Filter ℝ) (h : I ∈ l) : Tendsto (tail Q a b) l (𝓝 d) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [h] with p hp using (hd p hp).symm
    exact hLU ((tendsto_nhds_unique hL (hd' _ (Ioo_mem_nhdsGT hu))).trans
      (tendsto_nhds_unique (hd' _ (Ioo_mem_nhdsLT hu)) hU))
  let Z := {p : ℝ | R.IsRoot p}
  have : Finite Z := finite_coe_iff.mpr (Polynomial.finite_setOfPred_isRoot hR)
  -- Between distinct zeros of the stationary expression, Rolle's theorem gives a
  -- zero of its polynomial derivative numerator. Its finite root set separates the zeros.
  let A := criticalPoints Q a b
  let toCut : A → Set Z := fun p => {z | (z : ℝ) < (p : ℝ)}
  have key (p q : A) (hpq : (p : ℝ) < (q : ℝ)) : toCut p ≠ toCut q := by
    have hp : (p : ℝ) ∈ I := p.property.1
    have hq : (q : ℝ) ∈ I := q.property.1
    have hs : ∀ x ∈ Icc (p : ℝ) (q : ℝ), x ∈ I := fun x hx =>
      ⟨hp.1.trans_le hx.1, hx.2.trans_lt hq.2⟩
    obtain ⟨z, hz, hdz⟩ := exists_deriv_eq_zero hpq
      (fun x hx => (hDs x (hs x hx)).continuousAt.continuousWithinAt)
      (p.property.2.trans q.property.2.symm)
    have hz' := hs z (Ioo_subset_Icc_self hz)
    have hroot : R.IsRoot z := by
      rw [(hDs z hz').deriv] at hdz
      exact (div_eq_zero_iff.mp hdz).resolve_right (pow_ne_zero _ (hD z hz' (hQ z hz').ne').1)
    intro heq
    have hzq : (⟨z, hroot⟩ : Z) ∈ toCut q := hz.2
    rw [← heq] at hzq
    exact hz.1.not_gt hzq
  have hinj : Function.Injective toCut := by
    intro p q heq
    rcases lt_trichotomy (p : ℝ) (q : ℝ) with h | h | h
    · exact (key p q h heq).elim
    · exact Subtype.ext h
    · exact (key q p h heq.symm).elim
  exact finite_coe_iff.mp (Finite.of_injective toCut hinj)

private theorem binomialCDF_continuous (n r : ℕ) :
    Continuous (binomialCDF n r) := by
  unfold binomialCDF
  fun_prop

private theorem binomialCDF_self (n : ℕ) (p : ℝ) : binomialCDF n n p = 1 := by
  have h : p + (1 - p) = 1 := by ring
  simpa only [binomialCDF, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc, h, one_pow] using
    (add_pow p (1 - p) n).symm

private theorem binomialCDF_deriv (n r : ℕ) (hr : r < n) (p : ℝ) :
    HasDerivAt (binomialCDF n r)
      (-((n.choose r : ℝ) * (n - r : ℕ)) * p ^ r * (1 - p) ^ (n - r - 1)) p := by
  have hy : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
  induction r with
  | zero =>
    have hfun : binomialCDF n 0 = fun x : ℝ => (1 - x) ^ n := by
      funext x
      simp [binomialCDF]
    rw [hfun]
    refine (hy.fun_pow n).congr_deriv ?_
    simp
  | succ r ih =>
    have hfun : binomialCDF n (r + 1) = fun x : ℝ => binomialCDF n r x +
        (n.choose (r + 1) : ℝ) * (x ^ (r + 1) * (1 - x) ^ (n - (r + 1))) := by
      funext x
      simp only [binomialCDF, Finset.sum_range_succ (n := r + 1), mul_assoc]
    have hchoose : (n.choose (r + 1) : ℝ) * ((r : ℝ) + 1) =
        (n.choose r : ℝ) * (n - r : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq n r
    have hterm := (((hasDerivAt_id p).fun_pow (r + 1)).fun_mul
      (hy.fun_pow (n - (r + 1)))).const_mul (n.choose (r + 1) : ℝ)
    rw [hfun]
    refine ((ih (by omega)).fun_add hterm).congr_deriv ?_
    simp only [id_eq, Nat.cast_succ, Nat.add_sub_cancel, mul_one]
    rw [show n - r - 1 = n - (r + 1) by omega, ← hchoose]
    ring

private theorem binomialCDF_strictAnti (n r : ℕ) (hr : r < n) :
    StrictAntiOn (binomialCDF n r) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (binomialCDF_continuous n r).continuousOn ?_
  intro p hp
  rw [interior_Icc] at hp
  rw [(binomialCDF_deriv n r hr p).deriv]
  have hc : 0 < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr.le
  have hdiff : 0 < ((n - r : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hr
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hc hdiff))
    (pow_pos hp.1 _)) (pow_pos (sub_pos.mpr hp.2) _)

/-- The ceiling assigns a closed left endpoint and an open right endpoint to each trial count. -/
private theorem ceil_trial_iff (a c d p : ℝ) (ha : 0 < a) (hp : p ∈ Ioo (0 : ℝ) 1)
    (n : ℕ) (hc : c = (n : ℝ) + d) :
    ⌈a / p - d⌉ = (n : ℤ) ↔
      a < c ∧ a / c ≤ p ∧ p < (if c - 1 ≤ a then 1 else a / (c - 1)) := by
  have hpa : a < a / p := (lt_div_iff₀ hp.1).mpr (by nlinarith [mul_pos ha (sub_pos.mpr hp.2)])
  have hleft (hac : a < c) : a / p ≤ c ↔ a / c ≤ p := by
    rw [div_le_iff₀ hp.1, div_le_iff₀ (ha.trans hac), mul_comm p c]
  have hright : c - 1 < a / p ↔ p < (if c - 1 ≤ a then 1 else a / (c - 1)) := by
    by_cases h : c - 1 ≤ a
    · rw [if_pos h]
      exact ⟨fun _ => hp.2, fun _ => h.trans_lt hpa⟩
    · have hpos : 0 < c - 1 := ha.trans (lt_of_not_ge h)
      rw [if_neg h, lt_div_iff₀ hp.1, lt_div_iff₀ hpos, mul_comm p (c - 1)]
  rw [Int.ceil_eq_iff, Int.cast_natCast, ← hright]
  constructor
  · intro ⟨hl, hh⟩
    have hpc : a / p ≤ c := by rw [hc]; linarith
    have hac := hpa.trans_le hpc
    exact ⟨hac, (hleft hac).mp hpc, by rw [hc]; linarith⟩
  · rintro ⟨hac, hlo, hhi⟩
    have hpc := (hleft hac).mpr hlo
    rw [hc] at hhi hpc
    exact ⟨by linarith, by linarith⟩

private theorem trial_endpoints (a c : ℝ) (ha : 0 < a) (hac : a < c) :
    let lo := a / c
    let hi := if c - 1 ≤ a then 1 else a / (c - 1)
    0 < lo ∧ lo < hi ∧ hi ≤ 1 := by
  have hc := ha.trans hac
  have hlo : a / c < 1 := (div_lt_iff₀ hc).mpr (by simpa using hac)
  dsimp only
  refine ⟨div_pos ha hc, ?_⟩
  by_cases h : c - 1 ≤ a
  · rw [if_pos h]
    exact ⟨hlo, le_rfl⟩
  · have hpos : 0 < c - 1 := ha.trans (lt_of_not_ge h)
    rw [if_neg h]
    exact ⟨div_lt_div_of_pos_left ha hpos (by linarith),
      (div_le_iff₀ hpos).mpr (by simpa using (lt_of_not_ge h).le)⟩

private theorem binomial_tests (r : ℕ) (a d : ℝ) (ha : 0 < a) :
    let B := fun n p => binomialCDF n r p
    let F := poissonCDF a r
    let left := fun n : ℕ => a / ((n : ℝ) + d)
    let right := fun n : ℕ =>
      if (n : ℝ) + d - 1 ≤ a then 1 else a / ((n : ℝ) + d - 1)
    ((∀ n ≥ r, ∀ p ∈ Ioo (0 : ℝ) 1, ⌈a / p - d⌉ = (n : ℤ) → B n p < F) ↔
        ∀ n ≥ r, a < (n : ℝ) + d → B n (left n) < F) ∧
    ((∀ n ≥ r, ∀ p ∈ Ioo (0 : ℝ) 1, ⌈a / p - d⌉ = (n : ℤ) → F < B n p) ↔
        ∀ n ≥ r, a < (n : ℝ) + d → F ≤ B n (right n)) := by
  dsimp only
  let c (n : ℕ) : ℝ := n + d
  let lo (n : ℕ) := a / c n
  let hi (n : ℕ) := if c n - 1 ≤ a then 1 else a / (c n - 1)
  have he (n : ℕ) (hn : a < c n) :
      0 < lo n ∧ lo n < hi n ∧ hi n ≤ 1 := trial_endpoints a (c n) ha hn
  have hceil (n : ℕ) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
      ⌈a / p - d⌉ = (n : ℤ) ↔ a < c n ∧ lo n ≤ p ∧ p < hi n :=
    ceil_trial_iff a (c n) d p ha hp n rfl
  change ((_ ↔ ∀ n ≥ r, a < c n → binomialCDF n r (lo n) < poissonCDF a r) ∧
    (_ ↔ ∀ n ≥ r, a < c n → poissonCDF a r ≤ binomialCDF n r (hi n)))
  constructor
  · constructor
    · intro h n hr hn
      obtain ⟨h0, hh, h1⟩ := he n hn
      have hp : lo n ∈ Ioo 0 1 := ⟨h0, hh.trans_le h1⟩
      exact h n hr (lo n) hp ((hceil n (lo n) hp).mpr ⟨hn, le_rfl, hh⟩)
    · intro h n hr p hp hc
      obtain ⟨hn, hpl, _⟩ := (hceil n p hp).mp hc
      have H := h n hr hn
      rcases hr.eq_or_lt with rfl | hr
      · simpa only [binomialCDF_self] using H
      · have hab : lo n ∈ Icc 0 1 := ⟨(he n hn).1.le, hpl.trans hp.2.le⟩
        exact ((binomialCDF_strictAnti n r hr).antitoneOn hab (Ioo_subset_Icc_self hp) hpl).trans_lt H
  · constructor
    · intro h n hr hn
      obtain ⟨h0, hlt, h1⟩ := he n hn
      apply ge_of_tendsto
        (((binomialCDF_continuous n r).continuousAt (x := hi n)).tendsto.mono_left
          (show 𝓝[<] hi n ≤ 𝓝 (hi n) from nhdsWithin_le_nhds))
      filter_upwards [Ioo_mem_nhdsLT hlt] with p hp
      have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans hp.1, hp.2.trans_le h1⟩
      exact (h n hr p hp' ((hceil n p hp').mpr ⟨hn, hp.1.le, hp.2⟩)).le
    · intro h n hr p hp hc
      obtain ⟨hn, _, hpu⟩ := (hceil n p hp).mp hc
      rcases hr.eq_or_lt with rfl | hr
      · rw [binomialCDF_self]
        exact poissonCDF_lt_one a ha r
      · have hu : hi n ∈ Icc 0 1 := ⟨(hp.1.trans hpu).le, (he n hn).2.2⟩
        exact (h n hr.le hn).trans_lt
          (binomialCDF_strictAnti n r hr (Ioo_subset_Icc_self hp) hu hpu)

/-- A continuous endpoint extension turns any violation into an interior maximum. If a
maximum lies at the left endpoint, the interior witness is also a maximum. -/
private theorem below_iff_stationary (f : ℝ → ℝ) (u l v : ℝ) (hu : 0 < u)
    (hf : ContinuousOn f (Ioo 0 u)) (hl : Tendsto f (𝓝[>] 0) (𝓝 l))
    (hv : Tendsto f (𝓝[<] u) (𝓝 v)) (hne : v ≠ l) :
    (∀ x ∈ Ioo 0 u, f x < l) ↔
      v < l ∧ ∀ x ∈ Ioo 0 u, deriv f x = 0 → f x < l := by
  constructor
  · intro h
    have hvle : v ≤ l := by
      apply le_of_tendsto hv
      filter_upwards [Ioo_mem_nhdsLT hu] with x hx using (h x hx).le
    exact ⟨lt_of_le_of_ne hvle hne, fun x hx _ => h x hx⟩
  · rintro ⟨hvl, hs⟩ x hx
    by_contra! hbad
    let g := extendFrom (Ioo 0 u) f
    have g_eq : EqOn g f (Ioo 0 u) := extendFrom_extends hf
    have gc : ContinuousOn g (Icc 0 u) := continuousOn_Icc_extendFrom_Ioo hf hl hv
    have g0 : g 0 = l := eq_lim_at_left_extendFrom_Ioo hu hl
    have gu : g u = v := eq_lim_at_right_extendFrom_Ioo hu hv
    obtain ⟨y, hy, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hu.le) gc
    have hxl : l ≤ g x := (g_eq hx).symm ▸ hbad
    have hym : l ≤ g y := hxl.trans (hm (Ioo_subset_Icc_self hx))
    have hright : y ≠ u := by
      intro he
      rw [he, gu] at hym
      exact hvl.not_ge hym
    have hmax : ∃ w ∈ Ioo 0 u, IsLocalMax g w ∧ l ≤ g w := by
      by_cases hy0 : y = 0
      · have : IsMaxOn g (Icc 0 u) x := by
          intro z hz
          have hz' : g z ≤ g y := hm hz
          change g z ≤ g x
          exact hz'.trans (by simpa only [hy0, g0] using hxl)
        exact ⟨x, hx, this.isLocalMax (Icc_mem_nhds hx.1 hx.2), hxl⟩
      · have hY : y ∈ Ioo 0 u := ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), lt_of_le_of_ne hy.2 hright⟩
        exact ⟨y, hY, hm.isLocalMax (Icc_mem_nhds hY.1 hY.2), hym⟩
    obtain ⟨w, hw, hwmax, hwl⟩ := hmax
    have hev : f =ᶠ[𝓝 w] g := by
      filter_upwards [Ioo_mem_nhds hw.1 hw.2] with z hz using (g_eq hz).symm
    have hd : deriv f w = 0 := hev.deriv_eq.trans hwmax.deriv_eq_zero
    exact (hs w hw hd).not_ge ((g_eq hw) ▸ hwl)

private theorem beta_tests (r : ℕ) (a b : ℝ) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    let Q := tailPoly r a b
    let Cset := criticalPoints Q a b
    let D := Ioo 0 (min 1 (a / b))
    let E := fun p : ℝ => (1 - p) ^ (a / p - b) * Q.eval p
    let L := Real.exp (-a) * Q.eval 0
    Cset.Finite ∧
      ((∀ p ∈ D, 0 < integralDifference r a b p) ↔ b < a ∧ ∀ p ∈ Cset, E p < L) ∧
      ((∀ p ∈ D, integralDifference r a b p < 0) ↔ a ≤ b ∧ ∀ p ∈ Cset, L < E p) := by
  let Q := tailPoly r a b
  let Z := criticalPoints Q a b
  let u := endpoint a b
  let I := Ioo 0 u
  let E := tail Q a b
  let L := Real.exp (-a) * Q.eval 0
  let U : ℝ := if b < a then 0 else 1
  change Z.Finite ∧
    ((∀ p ∈ I, 0 < integralDifference r a b p) ↔ b < a ∧ ∀ p ∈ Z, E p < L) ∧
    ((∀ p ∈ I, integralDifference r a b p < 0) ↔ a ≤ b ∧ ∀ p ∈ Z, L < E p)
  have hu : 0 < u := endpoint_pos ha hb
  have hQ (p : ℝ) (hp : p ∈ I) : 0 < Q.eval p :=
    tailPoly_pos r hr a b p hp.1.le (positive_denominator hb hp)
  have hQ0 : 0 < Q.eval 0 := tailPoly_pos r hr a b 0 le_rfl (by simpa using ha)
  have hL0 : 0 < L := mul_pos (Real.exp_pos _) hQ0
  have hL1 : L < 1 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    simpa only [L, Q, tailPoly_zero, poissonCDF] using poissonCDF_lt_one a ha s
  have hLU : L ≠ U := by
    by_cases h : b < a
    · simpa only [U, if_pos h] using hL0.ne'
    · simpa only [U, if_neg h] using hL1.ne
  have hleft : Tendsto E (𝓝[>] 0) (𝓝 L) := left_limit Q a b
  have hright : Tendsto E (𝓝[<] u) (𝓝 U) := right_limit r hr a b ha hb
  have hd (p : ℝ) (hp : p ∈ I) := tail_deriv Q a b p hp (hQ p hp).ne'
  have hc : ContinuousOn E I := fun p hp => (hd p hp).continuousAt.continuousWithinAt
  have hs (p : ℝ) (hp : p ∈ I) : p ∈ Z ↔ deriv E p = 0 := by
    have hE : tail Q a b p ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr (less_one hp)) _) (hQ p hp)).ne'
    rw [(hd p hp).deriv, div_eq_zero_iff, mul_eq_zero]
    simp only [hE, false_or, pow_ne_zero _ hp.1.ne', or_false]
    exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
  have hfinite : Z.Finite :=
    finite_stationary Q a b L U hu hQ0.ne' hQ hleft hright hLU
  have hdiff (p : ℝ) (hp : p ∈ I) : integralDifference r a b p = L - E p := by
    have hz : 0 < a / p - b := by
      rw [sub_pos, lt_div_iff₀ hp.1]
      linarith [positive_denominator hb hp]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    unfold integralDifference
    rw [Nat.cast_succ, beta_integral _ _ hz hp.1 (less_one hp), gamma_integral _ ha,
      betaTail_eq _ _ _ _ hp.1.ne']
    simp only [L, Q, E, tail, tailPoly_zero, poissonCDF]
    ring
  have hpos :
      (∀ p ∈ I, 0 < integralDifference r a b p) ↔ (∀ p ∈ I, E p < L) := by
    refine forall_congr' fun p => imp_congr_right fun hp => ?_
    rw [hdiff p hp, sub_pos]
  have hneg :
      (∀ p ∈ I, integralDifference r a b p < 0) ↔ (∀ p ∈ I, -E p < -L) := by
    refine forall_congr' fun p => imp_congr_right fun hp => ?_
    rw [hdiff p hp, sub_neg, neg_lt_neg_iff]
  have hUL : U < L ↔ b < a := by
    by_cases h : b < a <;> simp [U, h, hL0, hL1.not_gt]
  have hUL' : -U < -L ↔ a ≤ b := by
    rw [neg_lt_neg_iff]
    by_cases h : b < a
    · simp [U, h, hL0.not_gt, not_le_of_gt h]
    · simp [U, h, hL1, le_of_not_gt h]
  have hsneg (p : ℝ) (hp : p ∈ I) : p ∈ Z ↔ deriv (fun x => -E x) p = 0 := by
    rw [((hd p hp).fun_neg).deriv, neg_eq_zero, ← (hd p hp).deriv]
    exact hs p hp
  have hT :
      (∀ p ∈ I, deriv E p = 0 → E p < L) ↔ (∀ p ∈ Z, E p < L) :=
    ⟨fun h p hp => h p hp.1 ((hs p hp.1).mp hp),
      fun h p hp hz => h p ((hs p hp).mpr hz)⟩
  have hT' :
      (∀ p ∈ I, deriv (fun x => -E x) p = 0 → -E p < -L) ↔ (∀ p ∈ Z, L < E p) :=
    ⟨fun h p hp => neg_lt_neg_iff.mp (h p hp.1 ((hsneg p hp.1).mp hp)),
      fun h p hp hz => neg_lt_neg_iff.mpr (h p ((hsneg p hp).mpr hz))⟩
  refine ⟨hfinite, ?_, ?_⟩
  · rw [hpos, below_iff_stationary E u L U hu hc hleft hright hLU.symm, hUL, hT]
  · have hl' : Tendsto (fun p => -E p) (𝓝[>] 0) (𝓝 (-L)) := hleft.neg
    have hu' : Tendsto (fun p => -E p) (𝓝[<] u) (𝓝 (-U)) := hright.neg
    rw [hneg, below_iff_stationary (fun p => -E p) u (-L) (-U) hu hc.neg hl' hu'
      (neg_injective.ne hLU.symm), hUL', hT']

end OMA.BetaGammaComparison

theorem OMA.solution : type_of% @OMA.S_mo_143589.main :=
  ⟨OMA.BetaGammaComparison.beta_tests, OMA.BetaGammaComparison.binomial_tests⟩

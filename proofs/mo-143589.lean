import OMAStatements.S_mo_143589

open Set Filter Polynomial ProbabilityTheory MeasureTheory
open scoped Topology

namespace OMA.X_mo_143589

open OMA.S_mo_143589

noncomputable def coeff (z : ℝ) (n : ℕ) : ℝ :=
  (∏ i ∈ Finset.range n, (z + (i : ℝ))) / (n.factorial : ℝ)

lemma factorial_ne (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by positivity

lemma index_ne (n : ℕ) : (n : ℝ) + 1 ≠ 0 := by positivity

lemma coeff_zero (z : ℝ) : coeff z 0 = 1 := by simp [coeff]

lemma coeff_step (z : ℝ) (n : ℕ) :
    coeff z (n + 1) * ((n : ℝ) + 1) = coeff z n * (z + n) := by
  simp only [coeff, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp [factorial_ne, index_ne]

lemma gamma_shift (z : ℝ) (hz : 0 < z) (n : ℕ) :
    Real.Gamma (z + n) = Real.Gamma z * (∏ i ∈ Finset.range n, (z + (i : ℝ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      Finset.prod_range_succ]
    ring

noncomputable def betaTail (r : ℕ) (z x : ℝ) : ℝ :=
  (1 - x) ^ z * ∑ i ∈ Finset.range r, coeff z i * x ^ i

noncomputable def gammaTail (r : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * ∑ i ∈ Finset.range r, x ^ i / (i.factorial : ℝ)

lemma betaTail_step (r : ℕ) (z x : ℝ) :
    betaTail (r + 1) z x = betaTail r z x + (1 - x) ^ z * (coeff z r * x ^ r) := by
  rw [betaTail, Finset.sum_range_succ, mul_add, betaTail]

lemma gammaTail_step (r : ℕ) (x : ℝ) :
    gammaTail (r + 1) x = gammaTail r x + Real.exp (-x) * (x ^ r / (r.factorial : ℝ)) := by
  rw [gammaTail, Finset.sum_range_succ, mul_add, gammaTail]

lemma sub_deriv (x : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
  simpa [Pi.sub_def] using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)

lemma rpow_deriv (z x : ℝ) (hx : x < 1) :
    HasDerivAt (fun t : ℝ => (1 - t) ^ z) (-(z * (1 - x) ^ (z - 1))) x := by
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    (sub_deriv x).rpow_const (p := z) (Or.inl (by linarith))

lemma exp_neg_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
  simpa using ((hasDerivAt_id x).neg.exp)

lemma betaTail_deriv (z x : ℝ) (hx : x < 1) (n : ℕ) :
    HasDerivAt (betaTail (n + 1) z)
      (-(coeff z n * (z + n) * x ^ n * (1 - x) ^ (z - 1))) x := by
  induction n with
  | zero =>
    have heq : betaTail 1 z = fun t => (1 - t) ^ z := funext fun t => by simp [betaTail, coeff_zero]
    simpa [heq, coeff_zero] using rpow_deriv z x hx
  | succ n ih =>
    have heq : betaTail (n + 1 + 1) z =
        fun t => betaTail (n + 1) z t + (1 - t) ^ z * (coeff z (n + 1) * t ^ (n + 1)) :=
      funext fun t => betaTail_step (n + 1) z t
    rw [heq]
    have hd := ih.add ((rpow_deriv z x hx).mul
      (((hasDerivAt_id x).pow (n + 1)).const_mul (coeff z (n + 1))))
    convert hd using 1 <;> try rfl
    push_cast
    simp only [Pi.pow_apply, id_eq, mul_one]
    have hz : (1 - x) ^ z = (1 - x) ^ (z - 1) * (1 - x) := by
      conv_lhs => rw [show z = (z - 1) + 1 by ring, Real.rpow_add (by linarith), Real.rpow_one]
    rw [hz, pow_succ x n]
    linear_combination ((1 - x) ^ (z - 1) * x ^ n) *
      (coeff_step z n).symm

lemma gammaTail_deriv (x : ℝ) (n : ℕ) :
    HasDerivAt (gammaTail (n + 1))
      (-(Real.exp (-x) * x ^ n / (n.factorial : ℝ))) x := by
  induction n with
  | zero =>
    have heq : gammaTail 1 = fun t => Real.exp (-t) := funext fun t => by simp [gammaTail]
    simpa [heq] using exp_neg_deriv x
  | succ n ih =>
    have heq : gammaTail (n + 1 + 1) =
        fun t => gammaTail (n + 1) t + Real.exp (-t) * (t ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
      funext (gammaTail_step (n + 1))
    rw [heq]
    have hd := ih.add ((exp_neg_deriv x).mul
      (((hasDerivAt_id x).pow (n + 1)).div_const ((n + 1).factorial : ℝ)))
    convert hd using 1 <;> try rfl
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, Pi.pow_apply, id_eq, mul_one]
    field_simp [factorial_ne, index_ne]
    <;> ring

lemma beta_density (n : ℕ) (z x : ℝ) (hz : 0 < z) (hx : 0 < x) (hx1 : x < 1) :
    betaPDFReal ((n + 1 : ℕ) : ℝ) z x =
      coeff z n * (z + n) * x ^ n * (1 - x) ^ (z - 1) := by
  have hn : 0 < z + (n : ℝ) := by positivity
  simp only [betaPDFReal, and_self_iff, hx, hx1, if_true, beta]
  push_cast
  rw [Real.Gamma_nat_eq_factorial]
  rw [show (n : ℝ) + 1 + z = (z + n) + 1 by ring,
    Real.Gamma_add_one hn.ne', gamma_shift z hz,
    show (n : ℝ) + 1 - 1 = (n : ℝ) by ring, Real.rpow_natCast]
  unfold coeff
  field_simp [factorial_ne, (Real.Gamma_pos_of_pos hz).ne']

lemma gamma_density (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    gammaPDFReal ((n + 1 : ℕ) : ℝ) 1 x = Real.exp (-x) * x ^ n / (n.factorial : ℝ) := by
  simp only [gammaPDFReal, hx, if_true, Real.one_rpow, one_mul]
  push_cast
  rw [Real.Gamma_nat_eq_factorial]
  rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring, Real.rpow_natCast]
  ring

lemma one_sub_rpow_cont (z : ℝ) :
    ContinuousOn (fun t : ℝ => (1 - t) ^ z) (Iio 1) := by
  intro x hx
  exact (rpow_deriv z x hx).continuousAt.continuousWithinAt

lemma betaTail_cont (r : ℕ) (z : ℝ) : ContinuousOn (betaTail r z) (Iio 1) := by
  refine (one_sub_rpow_cont z).mul (Continuous.continuousOn ?_)
  fun_prop

lemma betaTail_at_zero (n : ℕ) (z : ℝ) : betaTail (n + 1) z 0 = 1 := by
  induction n with
  | zero => simp [betaTail, coeff_zero]
  | succ n ih => rw [betaTail_step, ih]; simp

lemma gammaTail_at_zero (n : ℕ) : gammaTail (n + 1) 0 = 1 := by
  induction n with
  | zero => simp [gammaTail]
  | succ n ih => rw [gammaTail_step, ih]; simp

lemma beta_integral (n : ℕ) (z p : ℝ) (hz : 0 < z) (hp : 0 < p) (hp1 : p < 1) :
    (∫ t in 0..p, betaPDFReal ((n + 1 : ℕ) : ℝ) z t) = 1 - betaTail (n + 1) z p := by
  let den := fun x : ℝ => coeff z n * (z + n) * x ^ n * (1 - x) ^ (z - 1)
  have hsubset : Icc (0 : ℝ) p ⊆ Iio 1 := fun _ hx => hx.2.trans_lt hp1
  have hcts : ContinuousOn den (Icc (0 : ℝ) p) := by
    apply ContinuousOn.mono _ hsubset
    exact (Continuous.continuousOn (by fun_prop)).mul (one_sub_rpow_cont (z - 1))
  calc
    (∫ t in 0..p, betaPDFReal ((n + 1 : ℕ) : ℝ) z t) = ∫ t in 0..p, den t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with x hx
      rw [uIoc_of_le hp.le] at hx
      exact beta_density n z x hz hx.1 (hx.2.trans_lt hp1)
    _ = (-betaTail (n + 1) z p) - (-betaTail (n + 1) z 0) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.le
        ((betaTail_cont (n + 1) z).mono hsubset).neg _ (hcts.intervalIntegrable_of_Icc hp.le)
      intro x hx
      simpa only [neg_neg] using (betaTail_deriv z x (hx.2.trans hp1) n).neg
    _ = _ := by rw [betaTail_at_zero]; ring

lemma gamma_integral (n : ℕ) (a : ℝ) (ha : 0 < a) :
    (∫ t in 0..a, gammaPDFReal ((n + 1 : ℕ) : ℝ) 1 t) = 1 - gammaTail (n + 1) a := by
  let den := fun x : ℝ => Real.exp (-x) * x ^ n / (n.factorial : ℝ)
  have hcts : Continuous den := by dsimp [den]; fun_prop
  calc
    (∫ t in 0..a, gammaPDFReal ((n + 1 : ℕ) : ℝ) 1 t) = ∫ t in 0..a, den t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with x hx
      rw [uIoc_of_le ha.le] at hx
      exact gamma_density n x hx.1.le
    _ = (-gammaTail (n + 1) a) - (-gammaTail (n + 1) 0) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le
        (Continuous.continuousOn (by unfold gammaTail; fun_prop)) _ (hcts.intervalIntegrable 0 a)
      intro x hx
      have hd := (gammaTail_deriv x n).neg
      change HasDerivAt (fun t => -gammaTail (n + 1) t) (-(-den x)) x at hd
      simpa only [neg_neg] using hd
    _ = _ := by rw [gammaTail_at_zero]; ring


lemma poisson_lt_one {a : ℝ} (ha : 0 < a) (r : ℕ) : poissonCDF a r < 1 := by
  have hs : HasSum (fun n : ℕ => a ^ n / (n.factorial : ℝ)) (Real.exp a) := by
    simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp a
  have hsum : (∑ j ∈ Finset.range (r + 1), a ^ j / (j.factorial : ℝ)) < Real.exp a := by
    calc
      _ < ∑ j ∈ Finset.range (r + 2), a ^ j / (j.factorial : ℝ) := by
        rw [Finset.sum_range_succ (n := r + 1)]
        exact lt_add_of_pos_right _ (by positivity)
      _ ≤ Real.exp a := by
        rw [← hs.tsum_eq]
        exact hs.summable.sum_le_tsum (Finset.range (r + 2)) (fun _ _ => by positivity)
  unfold poissonCDF
  calc
    _ < Real.exp (-a) * Real.exp a := mul_lt_mul_of_pos_left hsum (by positivity)
    _ = 1 := by rw [← Real.exp_add]; simp

lemma binomial_cont (n r : ℕ) : Continuous (binomialCDF n r) := by
  unfold binomialCDF
  fun_prop

lemma binomial_zero (n : ℕ) (p : ℝ) : binomialCDF n 0 p = (1 - p) ^ n := by
  simp [binomialCDF]

lemma binomial_full {n r : ℕ} (h : n ≤ r) (p : ℝ) : binomialCDF n r p = 1 := by
  unfold binomialCDF
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) (fun i _ hi => ?_)]
  · calc
      _ = (p + (1 - p)) ^ n := by
        rw [add_pow]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 1 := by rw [show p + (1 - p) = 1 by ring, one_pow]
  · rw [Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma binomial_le_succ (n r : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialCDF n r p ≤ binomialCDF n (r + 1) p := by
  unfold binomialCDF
  rw [Finset.sum_range_succ (n := r + 1)]
  have : 0 ≤ 1 - p := by linarith
  apply le_add_of_nonneg_right
  positivity

lemma binomial_pascal {n r : ℕ} (hr : r < n) (p : ℝ) :
    binomialCDF (n + 1) (r + 1) p =
      (1 - p) * binomialCDF n (r + 1) p + p * binomialCDF n r p := by
  unfold binomialCDF
  rw [Finset.sum_range_succ' (n := r + 1), Finset.sum_range_succ' (n := r + 1)]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
  rw [mul_add, pow_succ (1 - p) n, mul_comm ((1 - p) ^ n) (1 - p)]
  rw [add_assoc, add_comm ((1 - p) * (1 - p) ^ n) (p * _), ← add_assoc,
    add_left_inj, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hil : i + 1 ≤ n := by simp only [Finset.mem_range] at hi; omega
  rw [Nat.choose_succ_succ', Nat.cast_add,
    show n + 1 - (i + 1) = n - i by omega,
    show n - i = n - (i + 1) + 1 by omega,
    pow_succ (1 - p) (n - (i + 1)), pow_succ p i]
  ring

lemma binomial_strict (n : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    (∀ r < n, binomialCDF n r y < binomialCDF n r x) ∧
    (∀ r, binomialCDF n r y ≤ binomialCDF n r x) := by
  induction n with
  | zero => exact ⟨fun r hr => (Nat.not_lt_zero r hr).elim,
      fun r => by rw [binomial_full (Nat.zero_le r), binomial_full (Nat.zero_le r)]⟩
  | succ n ih =>
    have hs : ∀ r < n + 1, binomialCDF (n + 1) r y < binomialCDF (n + 1) r x := by
      intro r hr
      cases r with
      | zero =>
        rw [binomial_zero, binomial_zero]
        exact pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
      | succ r =>
        have hr' : r < n := by omega
        rw [binomial_pascal hr', binomial_pascal hr']
        calc
          _ < (1 - y) * binomialCDF n (r + 1) x + y * binomialCDF n r x :=
            add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (ih.2 _) (by linarith))
              (mul_lt_mul_of_pos_left (ih.1 _ hr') (hx.trans hxy))
          _ ≤ _ := by
            have h := mul_nonneg (sub_nonneg.mpr hxy.le)
              (sub_nonneg.mpr (binomial_le_succ n r hx.le (hxy.le.trans hy)))
            nlinarith only [h]
    refine ⟨hs, fun r => ?_⟩
    by_cases hr : r < n + 1
    · exact (hs r hr).le
    · rw [binomial_full (by omega : n + 1 ≤ r), binomial_full (by omega : n + 1 ≤ r)]

noncomputable def leftEnd (a d : ℝ) (n : ℕ) : ℝ := a / ((n : ℝ) + d)

noncomputable def rightEnd (a d : ℝ) (n : ℕ) : ℝ :=
  if (n : ℝ) + d - 1 ≤ a then 1 else a / ((n : ℝ) + d - 1)

lemma ceil_interval {a d p : ℝ} {n : ℕ} (ha : 0 < a) :
    (p ∈ Ioo (0 : ℝ) 1 ∧ ⌈a / p - d⌉ = (n : ℤ)) ↔
      a < (n : ℝ) + d ∧ p ∈ Ico (leftEnd a d n) (rightEnd a d n) := by
  rw [Int.ceil_eq_iff]
  push_cast
  constructor
  · rintro ⟨⟨hp, hp1⟩, hl, hr⟩
    have hle : a / p ≤ (n : ℝ) + d := by linarith
    have hlt : (n : ℝ) + d - 1 < a / p := by linarith
    have hpos : 0 < (n : ℝ) + d := (div_pos ha hp).trans_le hle
    have hprod := (div_le_iff₀ hp).mp hle
    refine ⟨lt_of_le_of_lt hprod ?_, (div_le_iff₀ hpos).mpr (by linarith only [hprod]), ?_⟩
    · nlinarith only [mul_pos hpos (sub_pos.mpr hp1)]
    · unfold rightEnd
      split_ifs with h
      · exact hp1
      · have hb : 0 < (n : ℝ) + d - 1 := ha.trans (lt_of_not_ge h)
        exact (lt_div_iff₀ hb).mpr (by linarith only [(lt_div_iff₀ hp).mp hlt])
  · rintro ⟨hna, hleft, hright⟩
    have hm : 0 < (n : ℝ) + d := ha.trans hna
    have hp : 0 < p := (div_pos ha hm).trans_le hleft
    have hle : a / p ≤ (n : ℝ) + d :=
      (div_le_iff₀ hp).mpr (by linarith only [(div_le_iff₀ hm).mp hleft])
    unfold rightEnd at hright
    have hlt : p < 1 ∧ (n : ℝ) + d - 1 < a / p := by
      split_ifs at hright with h
      · refine ⟨hright, h.trans_lt ?_⟩
        exact (lt_div_iff₀ hp).mpr (by nlinarith only [mul_pos ha (sub_pos.mpr hright)])
      · have hb : a < (n : ℝ) + d - 1 := lt_of_not_ge h
        have hb0 := ha.trans hb
        exact ⟨hright.trans ((div_lt_one hb0).mpr hb),
          (lt_div_iff₀ hp).mpr (by linarith only [(lt_div_iff₀ hb0).mp hright])⟩
    exact ⟨⟨hp, hlt.1⟩, by linarith [hlt.2], by linarith⟩

lemma ends_order {a d : ℝ} {n : ℕ} (ha : 0 < a) (hn : a < (n : ℝ) + d) :
    0 < leftEnd a d n ∧ leftEnd a d n < rightEnd a d n ∧ rightEnd a d n ≤ 1 := by
  have hp := ha.trans hn
  refine ⟨div_pos ha hp, ?_⟩
  unfold leftEnd rightEnd
  split_ifs with h
  · exact ⟨(div_lt_one hp).mpr hn, le_rfl⟩
  · have hb : a < (n : ℝ) + d - 1 := lt_of_not_ge h
    exact ⟨div_lt_div_of_pos_left ha (ha.trans hb) (by linarith), ((div_lt_one (ha.trans hb)).mpr hb).le⟩

lemma binomial_left_test (r : ℕ) (a d : ℝ) (ha : 0 < a) :
    (∀ n ≥ r, ∀ p ∈ Ioo (0 : ℝ) 1, ⌈a / p - d⌉ = (n : ℤ) →
      binomialCDF n r p < poissonCDF a r) ↔
    ∀ n ≥ r, a < (n : ℝ) + d → binomialCDF n r (leftEnd a d n) < poissonCDF a r := by
  constructor
  · intro h n hn hna
    have hp := (ceil_interval ha).mpr ⟨hna, le_rfl, (ends_order ha hna).2.1⟩
    exact h n hn _ hp.1 hp.2
  · intro h n hn p hp hc
    obtain ⟨hna, hleft, hright⟩ := (ceil_interval ha).mp ⟨hp, hc⟩
    rcases eq_or_lt_of_le hleft with heq | hlt
    · simpa [← heq] using h n hn hna
    · exact ((binomial_strict n (ends_order ha hna).1 hlt hp.2.le).2 r).trans_lt (h n hn hna)

lemma binomial_right_test (r : ℕ) (a d : ℝ) (ha : 0 < a) :
    (∀ n ≥ r, ∀ p ∈ Ioo (0 : ℝ) 1, ⌈a / p - d⌉ = (n : ℤ) →
      poissonCDF a r < binomialCDF n r p) ↔
    ∀ n ≥ r, a < (n : ℝ) + d → poissonCDF a r ≤ binomialCDF n r (rightEnd a d n) := by
  constructor
  · intro h n hn hna
    let l := leftEnd a d n
    let u := rightEnd a d n
    have hlu : l < u := (ends_order ha hna).2.1
    have := right_nhdsWithin_Ioo_neBot hlu
    have hmem : ∀ᶠ p in 𝓝[Ioo l u] u, p ∈ Ioo l u := self_mem_nhdsWithin
    apply ge_of_tendsto ((binomial_cont n r).continuousWithinAt : Tendsto (binomialCDF n r)
      (𝓝[Ioo l u] u) (𝓝 (binomialCDF n r u)))
    filter_upwards [hmem] with p hp
    have hcp := (ceil_interval ha).mpr ⟨hna, hp.1.le, hp.2⟩
    exact (h n hn p hcp.1 hcp.2).le
  · intro h n hn p hp hc
    obtain ⟨hna, _, hright⟩ := (ceil_interval ha).mp ⟨hp, hc⟩
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rw [binomial_full le_rfl]
      exact poisson_lt_one ha r
    · exact (h n hn hna).trans_lt
        ((binomial_strict n hp.1 hright (ends_order ha hna).2.2).1 r hlt)


noncomputable def comparisonTail (Q : ℝ[X]) (a b p : ℝ) : ℝ :=
  (1 - p) ^ (a / p - b) * Q.eval p

noncomputable def stationaryNumerator (Q : ℝ[X]) (a b p : ℝ) : ℝ :=
  p ^ 2 * Q.derivative.eval p / Q.eval p - a * Real.log (1 - p) +
    (b * p ^ 2 - a * p) / (1 - p)

lemma eval_tailPoly (r : ℕ) (a b p : ℝ) :
    (tailPoly r a b).eval p = ∑ j ∈ Finset.range r, (1 / (j.factorial : ℝ)) *
      ∏ i ∈ Finset.range j, (a + ((i : ℝ) - b) * p) := by
  simp only [tailPoly, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X]

lemma tailPoly_zero (r : ℕ) (a b : ℝ) :
    (tailPoly r a b).eval 0 = ∑ j ∈ Finset.range r, a ^ j / (j.factorial : ℝ) := by
  rw [eval_tailPoly]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_zero, add_zero, Finset.prod_const, Finset.card_range]
  ring

lemma tailPoly_endpoint (n : ℕ) (a b : ℝ) (hb : b ≠ 0) :
    (tailPoly (n + 1) a b).eval (a / b) = 1 := by
  rw [eval_tailPoly, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, Finset.prod_range_zero, mul_one]
  rw [add_eq_right]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.prod_eq_zero (i := 0) (by simp)]
  · ring
  · push_cast
    field_simp
    <;> ring

lemma beta_shape {p a b : ℝ} (hb : 0 < b) (hp : p ∈ Ioo 0 (min 1 (a / b))) :
    0 < a / p - b := by
  have hlt := (lt_div_iff₀ hb).mp (lt_min_iff.mp hp.2).2
  exact sub_pos.mpr ((lt_div_iff₀ hp.1).mpr (by linarith))

lemma tailPoly_beta (r : ℕ) (a b p : ℝ) (hp : 0 < p) :
    comparisonTail (tailPoly r a b) a b p = betaTail r (a / p - b) p := by
  rw [comparisonTail, betaTail, eval_tailPoly]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hterm (i : ℕ) : a + ((i : ℝ) - b) * p = (a / p - b + i) * p := by
    field_simp
    <;> ring
  simp only [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, coeff]
  ring

lemma eval_tailPoly_pos (n : ℕ) {a b p : ℝ} (hb : 0 < b) (hp : p ∈ Ioo 0 (min 1 (a / b))) :
    0 < (tailPoly (n + 1) a b).eval p := by
  have hshape := beta_shape hb hp
  have hsum (j : ℕ) (hj : 0 < j) :
      0 < (1 / (j.factorial : ℝ)) * ∏ i ∈ Finset.range j, (a + ((i : ℝ) - b) * p) := by
    apply mul_pos (by positivity)
    apply Finset.prod_pos
    intro i _
    have heq : a + ((i : ℝ) - b) * p = (a / p - b + i) * p := by
      field_simp [hp.1.ne']
      <;> ring
    rw [heq]
    exact mul_pos (by positivity) hp.1
  rw [eval_tailPoly, Finset.sum_range_succ']
  have h := Finset.sum_nonneg (s := Finset.range n)
    (fun j _ => (hsum (j + 1) (by omega)).le)
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, Finset.prod_range_zero, one_mul] at *
  linarith

lemma limit_pos_lt_one (n : ℕ) {a b : ℝ} (ha : 0 < a) :
    0 < Real.exp (-a) * (tailPoly (n + 1) a b).eval 0 ∧
      Real.exp (-a) * (tailPoly (n + 1) a b).eval 0 < 1 := by
  rw [tailPoly_zero]
  refine ⟨mul_pos (Real.exp_pos _) ?_, poisson_lt_one ha n⟩
  rw [Finset.sum_range_succ']
  have h := Finset.sum_nonneg (s := Finset.range n)
    (fun j _ => show 0 ≤ a ^ (j + 1) / ((j + 1).factorial : ℝ) by positivity)
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  linarith

lemma integral_difference_eq (n : ℕ) {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : p ∈ Ioo 0 (min 1 (a / b))) :
    integralDifference (n + 1) a b p = Real.exp (-a) * (tailPoly (n + 1) a b).eval 0 -
      comparisonTail (tailPoly (n + 1) a b) a b p := by
  rw [integralDifference, beta_integral n _ _ (beta_shape hb hp) hp.1 (lt_min_iff.mp hp.2).1,
    gamma_integral n a ha, tailPoly_beta _ _ _ _ hp.1, tailPoly_zero, gammaTail]
  ring

lemma log_sub_deriv {p : ℝ} (hp : p < 1) :
    HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 / (1 - p))) p := by
  simpa [neg_div] using (sub_deriv p).log (show 1 - p ≠ 0 by linarith)

lemma exponent_deriv {p : ℝ} (a b : ℝ) (hp : p ≠ 0) :
    HasDerivAt (fun x : ℝ => a / x - b) (-(a / p ^ 2)) p := by
  have hd := ((hasDerivAt_const p a).div (hasDerivAt_id p) hp).sub_const b
  simpa [neg_div] using hd

lemma comparisonTail_deriv (Q : ℝ[X]) (a b p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hq : Q.eval p ≠ 0) :
    HasDerivAt (comparisonTail Q a b)
      (comparisonTail Q a b p / p ^ 2 * stationaryNumerator Q a b p) p := by
  have hd := (((exponent_deriv a b hp.ne').mul (log_sub_deriv hp1)).exp).mul (Q.hasDerivAt p)
  have hev : comparisonTail Q a b =ᶠ[𝓝 p]
      fun t => Real.exp ((a / t - b) * Real.log (1 - t)) * Q.eval t := by
    filter_upwards [Iio_mem_nhds hp1] with t ht
    rw [comparisonTail, Real.rpow_def_of_pos (sub_pos.mpr ht), mul_comm (Real.log (1 - t))]
  apply HasDerivAt.congr_of_eventuallyEq _ hev
  convert hd using 1 <;> try rfl
  rw [comparisonTail, stationaryNumerator, Real.rpow_def_of_pos (sub_pos.mpr hp1),
    mul_comm (Real.log (1 - p))]
  simp only [Pi.mul_apply]
  field_simp [hp.ne', hq, show 1 - p ≠ 0 by linarith]
  <;> ring

lemma comparisonTail_left (Q : ℝ[X]) (a b : ℝ) :
    Tendsto (comparisonTail Q a b) (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-a) * Q.eval 0)) := by
  have hder : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1) 0 := by
    simpa using log_sub_deriv (p := 0) zero_lt_one
  have hs : Tendsto (fun t : ℝ => Real.log (1 - t) / t) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
    convert hder.tendsto_slope_zero_right using 1
    ext t
    simp [div_eq_mul_inv, mul_comm, smul_eq_mul]
  have hl : Tendsto (fun t : ℝ => Real.log (1 - t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [ContinuousWithinAt] using hder.continuousAt.continuousWithinAt (s := Ioi 0)
  have he := (hs.const_mul a).sub (hl.const_mul b)
  simp only [mul_neg, mul_one, mul_zero, sub_zero] at he
  have hpoly : Tendsto (fun t => Q.eval t) (𝓝[>] (0 : ℝ)) (𝓝 (Q.eval 0)) :=
    (Q.hasDerivAt 0).continuousAt.continuousWithinAt
  apply ((Real.continuous_exp.continuousAt.tendsto.comp he).mul hpoly).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht
  simp only [Function.comp_apply, comparisonTail, Real.rpow_def_of_pos (sub_pos.mpr ht)]
  congr 1
  congr 1
  ring

lemma comparisonTail_right_zero (Q : ℝ[X]) {a b : ℝ} (hba : b < a) :
    Tendsto (comparisonTail Q a b) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hl : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ => 1 - p) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Iio 1) (x := (1 : ℝ))
  have hr : Tendsto (fun p : ℝ => a / p - b) (𝓝[<] (1 : ℝ)) (𝓝 (a - b)) := by
    simpa [ContinuousWithinAt] using (exponent_deriv a b (one_ne_zero : (1 : ℝ) ≠ 0)).continuousAt.continuousWithinAt
      (s := Iio 1)
  have hpow := (Real.continuousAt_rpow_of_pos (0, a - b) (sub_pos.mpr hba)).tendsto.comp (hl.prodMk_nhds hr)
  have hg : Tendsto (fun p : ℝ => Q.eval p) (𝓝[<] (1 : ℝ)) (𝓝 (Q.eval 1)) :=
    (Q.hasDerivAt 1).continuousAt.continuousWithinAt
  unfold comparisonTail
  simpa [Function.comp_def, Real.zero_rpow (sub_pos.mpr hba).ne'] using hpow.mul hg

lemma comparisonTail_right_inside (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
    Tendsto (comparisonTail (tailPoly (n + 1) a b) a b) (𝓝[<] (a / b)) (𝓝 1) := by
  let t := a / b
  have ht : 0 < t := div_pos ha hb
  have ht1 : t < 1 := (div_lt_one hb).mpr hab
  have hexp : a / t - b = 0 := by dsimp [t]; field_simp [ha.ne', hb.ne']; simp
  have hl : ContinuousAt (fun p : ℝ => 1 - p) t := by fun_prop
  have hr := (exponent_deriv a b ht.ne').continuousAt
  have hpow := (Real.continuousAt_rpow_of_ne (1 - t, a / t - b) (sub_pos.mpr ht1).ne').tendsto.comp
    (hl.tendsto.prodMk_nhds hr.tendsto)
  have hg := ((tailPoly (n + 1) a b).hasDerivAt t).continuousAt.tendsto
  have hend : (tailPoly (n + 1) a b).eval t = 1 := tailPoly_endpoint n a b hb.ne'
  have htend : Tendsto (comparisonTail (tailPoly (n + 1) a b) a b) (𝓝 t) (𝓝 1) := by
    unfold comparisonTail
    simpa [Function.comp_def, hexp, hend] using hpow.mul hg
  exact htend.mono_left (nhdsWithin_le_nhds (s := Iio t))

lemma comparisonTail_right_equal (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (comparisonTail (tailPoly (n + 1) a a) a a) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hl : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun p : ℝ => 1 - p) := by fun_prop
      simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Iio 1) (x := (1 : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with p (hp : p < 1)
      exact sub_pos.mpr hp
  have hlmul := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).comp hl
  have hd : Tendsto (fun p : ℝ => a / p) (𝓝[<] (1 : ℝ)) (𝓝 a) := by
    have hh : ContinuousAt (fun p : ℝ => a / p) 1 := by
      exact continuousAt_const.div continuousAt_id one_ne_zero
    simpa [ContinuousWithinAt] using hh.continuousWithinAt (s := Iio 1)
  have he : Tendsto (fun p : ℝ => (a / p - a) * Real.log (1 - p)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hg := hd.mul hlmul
    rw [mul_zero] at hg
    apply hg.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with p hp
    simp only [Function.comp_apply, Real.rpow_one]
    field_simp [ne_of_gt (show 0 < p from hp)]
  have hend : (tailPoly (n + 1) a a).eval 1 = 1 := by
    simpa [div_self ha.ne'] using tailPoly_endpoint n a a ha.ne'
  have hg : Tendsto (fun p => (tailPoly (n + 1) a a).eval p) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hcts := ((tailPoly (n + 1) a a).hasDerivAt 1).continuousAt.continuousWithinAt (s := Iio 1)
    simpa only [ContinuousWithinAt, hend] using hcts
  have hlim := (Real.continuous_exp.continuousAt.tendsto.comp he).mul hg
  rw [Real.exp_zero, one_mul] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with p (hp : p < 1)
  simp only [Function.comp_apply, comparisonTail, Real.rpow_def_of_pos (sub_pos.mpr hp)]
  congr 1
  congr 1
  ring


lemma finite_zeros_of_deriv (f : ℝ → ℝ) (u : ℝ)
    (hc : ContinuousOn f (Ioo 0 u))
    (hd : {x ∈ Ioo 0 u | deriv f x = 0}.Finite) :
    {x ∈ Ioo 0 u | f x = 0}.Finite := by
  classical
  let S := {x ∈ Ioo 0 u | deriv f x = 0}
  let T := {x ∈ Ioo 0 u | f x = 0}
  let : Fintype S := hd.fintype
  let code : T → Set S := fun x => {y | (y : ℝ) < (x : ℝ)}
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective code
  intro x y hxy
  have distinct_codes (v w : T) (hvw : (v : ℝ) < (w : ℝ)) : code v ≠ code w := by
    have hsub : Icc (v : ℝ) (w : ℝ) ⊆ Ioo 0 u :=
      fun z hz => ⟨v.property.1.1.trans_le hz.1, hz.2.trans_lt w.property.1.2⟩
    obtain ⟨t, ht, htd⟩ := exists_deriv_eq_zero hvw (hc.mono hsub)
      (v.property.2.trans w.property.2.symm)
    let tS : S := ⟨t, hsub (Ioo_subset_Icc_self ht), htd⟩
    intro heq
    have hm : tS ∈ code w := ht.2
    rw [← heq] at hm
    exact (not_lt_of_ge ht.1.le) hm
  apply Subtype.ext
  rcases lt_trichotomy (x : ℝ) (y : ℝ) with h | h | h
  · exact (distinct_codes x y h hxy).elim
  · exact h
  · exact (distinct_codes y x h hxy.symm).elim

lemma logderiv_factor (W : ℝ[X]) (m : ℕ) {p : ℝ}
    (hp : p ≠ 1) (hw : W.eval p ≠ 0) :
    let Q := (X - C 1) ^ m * W
    Q.derivative.eval p / Q.eval p = (m : ℝ) / (p - 1) + W.derivative.eval p / W.eval p := by
  cases m with
  | zero => simp
  | succ m =>
    dsimp only
    simp only [derivative_mul, derivative_pow_succ, derivative_X_sub_C, mul_one,
      eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    rw [pow_succ (p - 1) m]
    push_cast
    field_simp [sub_ne_zero.mpr hp, hw]

lemma numerator_derivative (Q : ℝ[X]) {a b u : ℝ} (ha : 0 < a) (hu : u ≤ 1)
    (hq0 : Q ≠ 0) (hq : ∀ p ∈ Ioo 0 u, Q.eval p ≠ 0) :
    ∃ N : ℝ[X], N ≠ 0 ∧
      ∀ p ∈ Ioo 0 u, deriv (stationaryNumerator Q a b) p = 0 → N.eval p = 0 := by
  let m := Q.rootMultiplicity 1
  let W := Q /ₘ (X - C 1) ^ m
  have hW1 : W.eval 1 ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero 1 hq0
  have hQ : Q = (X - C 1) ^ m * W := (pow_mul_divByMonic_rootMultiplicity_eq Q 1).symm
  have hW (p : ℝ) (hp : p ∈ Ioo 0 u) : W.eval p ≠ 0 := by
    have hh := hq p hp
    rw [hQ, eval_mul] at hh
    exact right_ne_zero_of_mul hh
  let c : ℝ := b - (m : ℝ)
  let T : ℝ[X] := X ^ 2 * W.derivative
  let R : ℝ[X] := T.derivative * W - T * W.derivative - C c * W ^ 2
  let N : ℝ[X] := (1 - X) ^ 2 * R + (C (c - a) + C a * (1 - X)) * W ^ 2
  have hN : N ≠ 0 := by
    intro hz
    by_cases hc : c - a = 0
    · have hv := congrArg (fun P : ℝ[X] => P.derivative.eval 1) hz
      simp [N, hc, derivative_add, derivative_mul, derivative_sub, derivative_pow_succ] at hv
      rcases hv with h | h
      · linarith
      · exact hW1 h
    · have hv := congrArg (fun P : ℝ[X] => P.eval 1) hz
      simp [N, hc, hW1] at hv
  let G := fun p : ℝ => T.eval p / W.eval p - c * p + (c - a) / (1 - p) -
    a * Real.log (1 - p) + (a - c)
  have hG (p : ℝ) (hp : p ∈ Ioo 0 u) : G p = stationaryNumerator Q a b p := by
    have hp1 : p < 1 := hp.2.trans_le hu
    have hratio : Q.derivative.eval p / Q.eval p = (m : ℝ) / (p - 1) +
        W.derivative.eval p / W.eval p := by
      rw [hQ]
      exact logderiv_factor W m hp1.ne (hW p hp)
    rw [stationaryNumerator, mul_div_assoc, hratio]
    simp only [G, T, eval_mul, eval_pow, eval_X, c]
    field_simp [show (1 : ℝ) - p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith, hW p hp]
    <;> ring
  refine ⟨N, hN, fun p hp hpz => ?_⟩
  have hp1 : p < 1 := hp.2.trans_le hu
  have hden : (1 : ℝ) - p ≠ 0 := by linarith
  have hGd := (((((T.hasDerivAt p).div (W.hasDerivAt p) (hW p hp)).sub
    ((hasDerivAt_id p).const_mul c)).add
    ((hasDerivAt_const p (c - a)).div (sub_deriv p) hden)).sub
    ((log_sub_deriv hp1).const_mul a)).add_const (a - c)
  have hG' : HasDerivAt G (N.eval p / ((1 - p) ^ 2 * W.eval p ^ 2)) p := by
    convert hGd using 1 <;> try rfl
    simp only [N, R, eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_C, eval_X,
      zero_mul, mul_one]
    field_simp [hden, hW p hp]
    <;> ring
  have hf' := hG'.congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds hp.1 hp.2) fun t ht => (hG t ht).symm)
  exact (div_eq_zero_iff.mp (hf'.deriv.symm.trans hpz)).resolve_right
    (mul_ne_zero (pow_ne_zero _ hden) (pow_ne_zero _ (hW p hp)))

lemma critical_finite (Q : ℝ[X]) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq : ∀ p ∈ Ioo 0 (min 1 (a / b)), Q.eval p ≠ 0) :
    (criticalPoints Q a b).Finite := by
  let u := min 1 (a / b)
  have hu : 0 < u := lt_min zero_lt_one (div_pos ha hb)
  have hq0 : Q ≠ 0 := by
    obtain ⟨p, hp⟩ := nonempty_Ioo.mpr hu
    intro heq
    simpa [heq] using hq p hp
  have hu1 : u ≤ 1 := min_le_left _ _
  obtain ⟨N, hN, hroots⟩ := numerator_derivative Q ha hu1 hq0 hq
  apply finite_zeros_of_deriv (stationaryNumerator Q a b) u
  · intro p hp
    have hq' := (Q.hasDerivAt p).continuousAt
    have hqd := (Q.derivative.hasDerivAt p).continuousAt
    have hlog := (log_sub_deriv (hp.2.trans_le hu1)).continuousAt
    unfold stationaryNumerator
    refine ContinuousAt.continuousWithinAt ?_
    fun_prop (disch := first | exact hq p hp | linarith [hp.2.trans_le hu1])
  · exact (N.finite_setOfPred_isRoot hN).subset (fun p hp => hroots p hp.1 hp.2)


lemma upper_sign_of_stationary {f g : ℝ → ℝ} {u l r : ℝ} (hu : 0 < u)
    (hd : ∀ p ∈ Ioo 0 u, HasDerivAt f (g p) p)
    (hleft : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 l))
    (hright : Tendsto f (𝓝[<] u) (𝓝 r))
    (hr : r < l) (hcrit : ∀ p ∈ Ioo 0 u, g p = 0 → f p < l) :
    ∀ p ∈ Ioo 0 u, f p < l := by
  have hcts : ContinuousOn f (Ioo 0 u) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  let F := extendFrom (Ioo 0 u) f
  have hext : ∀ x ∈ Ioo 0 u, F x = f x := extendFrom_extends hcts
  have hl : F 0 = l := by
    apply extendFrom_eq
    · rw [closure_Ioo hu.ne]; exact left_mem_Icc.mpr hu.le
    · rw [nhdsWithin_Ioo_eq_nhdsGT hu]; exact hleft
  have hru : F u = r := by
    apply extendFrom_eq
    · rw [closure_Ioo hu.ne]; exact right_mem_Icc.mpr hu.le
    · rw [nhdsWithin_Ioo_eq_nhdsLT hu]; exact hright
  have hF : ContinuousOn F (Icc 0 u) := continuousOn_Icc_extendFrom_Ioo hcts hleft hright
  have hstat {p : ℝ} (hp : p ∈ Ioo 0 u) (hm : IsLocalMax f p) : f p < l :=
    hcrit p hp (hm.hasDerivAt_eq_zero (hd p hp))
  have hall : ∀ p ∈ Ioo 0 u, f p ≤ l := by
    intro p hp
    by_contra! hbad
    obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨p, Ioo_subset_Icc_self hp⟩ hF
    have hpq : F p ≤ F q := hmax (Ioo_subset_Icc_self hp)
    rw [hext p hp] at hpq
    have hqin : q ∈ Ioo 0 u := by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hq with rfl | rfl | hqin
      · rw [hl] at hpq; linarith
      · rw [hru] at hpq; linarith
      · exact hqin
    have hmq : IsLocalMax f q := by
      filter_upwards [Ioo_mem_nhds hqin.1 hqin.2] with t ht
      have hle : F t ≤ F q := hmax (Ioo_subset_Icc_self ht)
      rwa [hext t ht, hext q hqin] at hle
    have hqgood := hstat hqin hmq
    rw [hext q hqin] at hpq
    linarith
  intro p hp
  rcases lt_or_eq_of_le (hall p hp) with hlt | heq
  · exact hlt
  · apply hstat hp
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with t ht
    exact (hall t ht).trans_eq heq.symm

lemma beta_tests (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let Q := tailPoly (n + 1) a b
    let D := Ioo 0 (min 1 (a / b))
    let C := criticalPoints Q a b
    let E := comparisonTail Q a b
    let L := Real.exp (-a) * Q.eval 0
    C.Finite ∧
    ((∀ p ∈ D, 0 < integralDifference (n + 1) a b p) ↔ b < a ∧ ∀ p ∈ C, E p < L) ∧
    ((∀ p ∈ D, integralDifference (n + 1) a b p < 0) ↔ a ≤ b ∧ ∀ p ∈ C, L < E p) := by
  intro Q D C E L
  let u := min 1 (a / b)
  have hu : 0 < u := lt_min zero_lt_one (div_pos ha hb)
  have hu1 : u ≤ 1 := min_le_left _ _
  have hpos (p : ℝ) (hp : p ∈ D) : 0 < Q.eval p := eval_tailPoly_pos n hb hp
  have hind (p : ℝ) (hp : p ∈ D) : integralDifference (n + 1) a b p = L - E p :=
    integral_difference_eq n ha hb hp
  have hL : 0 < L ∧ L < 1 := limit_pos_lt_one n ha
  have hleft : Tendsto E (𝓝[>] (0 : ℝ)) (𝓝 L) := comparisonTail_left Q a b
  have hrzero (hba : b < a) : Tendsto E (𝓝[<] u) (𝓝 0) := by
    have h : u = 1 := min_eq_left ((le_div_iff₀ hb).mpr (by linarith))
    rw [h]
    exact comparisonTail_right_zero Q hba
  have hrone (hab : a ≤ b) : Tendsto E (𝓝[<] u) (𝓝 1) := by
    rcases lt_or_eq_of_le hab with hlt | heq
    · have h : u = a / b := min_eq_right ((div_le_one hb).mpr hab)
      rw [h]
      exact comparisonTail_right_inside n ha hb hlt
    · have h : u = 1 := by simp [u, heq, hb.ne']
      rw [h]
      subst b
      exact comparisonTail_right_equal n ha
  let g : ℝ → ℝ := fun p => E p / p ^ 2 * stationaryNumerator Q a b p
  have hd (p : ℝ) (hp : p ∈ D) : HasDerivAt E (g p) p :=
    comparisonTail_deriv Q a b p hp.1 (hp.2.trans_le hu1) (hpos p hp).ne'
  have hg (p : ℝ) (hp : p ∈ D) (hz : g p = 0) : p ∈ C := by
    have he : 0 < E p := mul_pos (Real.rpow_pos_of_pos (by linarith [hp.2.trans_le hu1]) _)
      (hpos p hp)
    refine ⟨hp, ?_⟩
    rcases mul_eq_zero.mp hz with hh | hh
    · exact ((div_pos he (pow_pos hp.1 2)).ne' hh).elim
    · exact hh
  have hm (p : ℝ) (hp : p ∈ C) : p ∈ D := hp.1
  have hlim_le (c : ℝ) {l : ℝ} (hlim : Tendsto E (𝓝[<] u) (𝓝 l))
      (h : ∀ p ∈ D, E p ≤ c) : l ≤ c := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hu] at hlim
    have := right_nhdsWithin_Ioo_neBot hu
    exact le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun p hp => h p hp)
  have hlim_ge (c : ℝ) {l : ℝ} (hlim : Tendsto E (𝓝[<] u) (𝓝 l))
      (h : ∀ p ∈ D, c ≤ E p) : c ≤ l := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hu] at hlim
    have := right_nhdsWithin_Ioo_neBot hu
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun p hp => h p hp)
  refine ⟨critical_finite Q ha hb (fun p hp => (hpos p hp).ne'), ?_, ?_⟩
  · constructor
    · intro h
      have hs (p : ℝ) (hp : p ∈ D) : E p < L := by
        have h' := h p hp
        rw [hind p hp] at h'
        linarith
      refine ⟨?_, fun p hp => hs p (hm p hp)⟩
      by_contra! hab
      exact (not_le_of_gt hL.2) (hlim_le L (hrone hab) (fun p hp => (hs p hp).le))
    · rintro ⟨hba, h⟩ p hp
      have hs := upper_sign_of_stationary hu hd hleft (hrzero hba) hL.1
        (fun q hq hz => h q (hg q hq hz)) p hp
      rw [hind p hp]
      exact sub_pos.mpr hs
  · constructor
    · intro h
      have hs (p : ℝ) (hp : p ∈ D) : L < E p := by
        have h' := h p hp
        rw [hind p hp] at h'
        linarith
      refine ⟨?_, fun p hp => hs p (hm p hp)⟩
      by_contra! hba
      exact (not_le_of_gt hL.1) (hlim_ge L (hrzero hba) (fun p hp => (hs p hp).le))
    · rintro ⟨hab, h⟩ p hp
      have hs := upper_sign_of_stationary hu (f := fun q => -E q) (g := fun q => -g q)
        (fun q hq => (hd q hq).neg) hleft.neg (hrone hab).neg (neg_lt_neg hL.2)
        (fun q hq hz => neg_lt_neg (h q (hg q hq (neg_eq_zero.mp hz)))) p hp
      rw [hind p hp]
      exact sub_neg.mpr (neg_lt_neg_iff.mp hs)

end OMA.X_mo_143589

theorem OMA.solution : type_of% @OMA.S_mo_143589.main := by
  refine ⟨?_, ?_⟩
  · intro r a b hr ha hb
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    exact OMA.X_mo_143589.beta_tests n a b ha hb
  · intro r a d ha
    exact ⟨OMA.X_mo_143589.binomial_left_test r a d ha, OMA.X_mo_143589.binomial_right_test r a d ha⟩

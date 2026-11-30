import OMAStatements.S_mo_487947

open Filter Topology Complex

namespace OMA.Mo487947Disproof

open OMA.S_mo_487947

/-- Doubly-exponential frequencies `M k = 2 ^ (2 ^ (k + 1))`. -/
private def M (k : ℕ) : ℕ := 2 ^ (2 ^ (k + 1))

private lemma M_ge_four (k : ℕ) : 4 ≤ M k := by
  unfold M
  have h1 : 2 ≤ 2 ^ (k + 1) := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (2 ^ (k + 1)) := Nat.pow_le_pow_right (by norm_num) h1

private lemma M_pos (k : ℕ) : 0 < M k := lt_of_lt_of_le (by norm_num) (M_ge_four k)

private lemma M_succ_gt (k : ℕ) : M k + 1 < M (k + 1) := by
  unfold M
  have hsq : 2 ^ (2 ^ (k + 1 + 1)) = (2 ^ (2 ^ (k + 1))) ^ 2 := by
    rw [← pow_mul, pow_succ]
  rw [hsq]
  have h4 : 4 ≤ 2 ^ (2 ^ (k + 1)) := M_ge_four k
  nlinarith

/-- Paired frequencies `M_0, M_0 + 1, M_1, M_1 + 1, ...` -/
private def lam (n : ℕ) : ℕ :=
  if n % 2 = 0 then M (n / 2) else M (n / 2) + 1

/-- Alternating coefficients `+1, -1, +1, -1, ...` -/
private def a (n : ℕ) : ℂ :=
  if n % 2 = 0 then 1 else -1

private lemma lam_pos (n : ℕ) : 0 < lam n := by
  unfold lam
  split_ifs
  · exact M_pos _
  · exact Nat.succ_pos _

private lemma lam_strictMono : StrictMono lam := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  unfold lam
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    have hd : (n + 1) / 2 = n / 2 := by omega
    rw [if_pos h, if_neg h1, hd]
    omega
  · have h1 : (n + 1) % 2 = 0 := by omega
    have hd : (n + 1) / 2 = n / 2 + 1 := by omega
    rw [if_neg h, if_pos h1, hd]
    exact M_succ_gt (n / 2)

private lemma lam_rpow_tendsto :
    Tendsto (fun n : ℕ => ((lam n : ℝ)) ^ (1 / (n : ℝ))) atTop atTop := by
  -- For n ≥ 1, lam n ≥ 2 ^ (2 ^ (n/2 + 1)), so (lam n)^(1/n) ≥ 2 ^ (2^(n/2 + 1) / n) → ∞
  have hge : ∀ n : ℕ, 1 ≤ n →
      (2 : ℝ) ^ (((2 ^ (n / 2 + 1) : ℕ) : ℝ) / (n : ℝ)) ≤ ((lam n : ℝ)) ^ (1 / (n : ℝ)) := by
    intro n hn
    have hlam_ge : (2 : ℝ) ^ (2 ^ (n / 2 + 1)) ≤ (lam n : ℝ) := by
      have hnat : M (n / 2) ≤ lam n := by
        unfold lam; split_ifs <;> omega
      exact_mod_cast hnat
    have hpow := Real.rpow_le_rpow (by positivity) hlam_ge
      (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    have hlhs : ((2 : ℝ) ^ (2 ^ (n / 2 + 1))) ^ (1 / (n : ℝ)) =
        (2 : ℝ) ^ (((2 ^ (n / 2 + 1) : ℕ) : ℝ) / (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]
    rwa [hlhs] at hpow
  -- Show (2^(n/2 + 1) : ℝ) / n → ∞
  have hexp_tendsto : Tendsto (fun n : ℕ => ((2 ^ (n / 2 + 1) : ℕ) : ℝ) / (n : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    -- For m ≥ 4, 2^m ≥ m^2, so for n ≥ 8, 2^(n/2+1) / n ≥ (n/2+1)^2 / n ≥ n/4
    have hpow_sq : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
        calc
          (k + 1) ^ 2 ≤ 2 * k ^ 2 := hstep
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by rw [pow_succ']
    let N : ℕ := max 8 (4 * Nat.ceil B + 4)
    refine ⟨N, fun n hn => ?_⟩
    have hn8 : 8 ≤ n := le_trans (le_max_left _ _) hn
    have hm4 : 4 ≤ n / 2 + 1 := by omega
    have hsq := hpow_sq (n / 2 + 1) hm4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : (n : ℝ) / 4 ≤ ((2 ^ (n / 2 + 1) : ℕ) : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hn_pos]
      have hsq_r : (((n / 2 + 1) ^ 2 : ℕ) : ℝ) ≤ ((2 ^ (n / 2 + 1) : ℕ) : ℝ) := by
        exact_mod_cast hsq
      have h2 : (n : ℝ) ≤ 2 * ((n / 2 + 1 : ℕ) : ℝ) := by
        have : n ≤ 2 * (n / 2 + 1) := by omega
        exact_mod_cast this
      have h3 : (n : ℝ) ^ 2 ≤ 4 * (((n / 2 + 1) ^ 2 : ℕ) : ℝ) := by
        push_cast at h2 ⊢
        nlinarith
      nlinarith
    have hB : B ≤ (n : ℝ) / 4 := by
      have h4 : 4 * Nat.ceil B + 4 ≤ n := le_trans (le_max_right _ _) hn
      have h4r : 4 * (Nat.ceil B : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast h4
      linarith [Nat.le_ceil B]
    linarith
  have h2_tendsto : Tendsto (fun n : ℕ => (2 : ℝ) ^ (((2 ^ (n / 2 + 1) : ℕ) : ℝ) / (n : ℝ)))
      atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hexp_tendsto
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, hge⟩) h2_tendsto

/-- Paired term `g k s = (M k)^(-s) - (M k + 1)^(-s)`. -/
private noncomputable def g (k : ℕ) (s : ℂ) : ℂ :=
  (M k : ℂ) ^ (-s) - ((M k + 1 : ℕ) : ℂ) ^ (-s)

private lemma norm_nat_cpow (m : ℕ) (hm : 0 < m) (w : ℂ) :
    ‖(m : ℂ) ^ w‖ = (m : ℝ) ^ w.re := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [show (m : ℂ) = ((m : ℝ) : ℂ) by simp]
  exact Complex.norm_cpow_eq_rpow_re_of_pos hm_pos w

private lemma differentiable_g (k : ℕ) : Differentiable ℂ (g k) := by
  unfold g
  have h1 : 0 < ((M k : ℂ)).re := by simp [M_pos k]
  have h2 : 0 < (((M k + 1 : ℕ) : ℂ)).re := by simp; positivity
  have hd1 : Differentiable ℂ (fun s : ℂ => (M k : ℂ) ^ (-s)) :=
    (differentiable_const _).cpow differentiable_neg (fun _ => Or.inl h1)
  have hd2 : Differentiable ℂ (fun s : ℂ => ((M k + 1 : ℕ) : ℂ) ^ (-s)) :=
    (differentiable_const _).cpow differentiable_neg (fun _ => Or.inl h2)
  exact hd1.sub hd2

/-- Crucial FTC estimate: for `s.re > -1`, `‖g k s‖ ≤ ‖s‖ * (M k : ℝ) ^ (-s.re - 1)`. -/
private lemma norm_g_le (k : ℕ) {s : ℂ} (hs : -1 < s.re) :
    ‖g k s‖ ≤ ‖s‖ * (M k : ℝ) ^ (-s.re - 1) := by
  have hM_pos : (0 : ℝ) < (M k : ℝ) := by exact_mod_cast M_pos k
  let a0 : ℝ := (M k : ℝ)
  let b0 : ℝ := (M k : ℝ) + 1
  have hab : a0 ≤ b0 := by linarith
  have hcpow_exp : ∀ (x : ℝ) (w : ℂ), 0 < x → (x : ℂ) ^ w = Complex.exp (w * (Real.log x : ℂ)) := by
    intro x w hx
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hx)),
      Complex.ofReal_log (le_of_lt hx), mul_comm]
  -- FTC using exp(-s * log x)
  have hderiv : ∀ t ∈ Set.uIcc a0 b0,
      HasDerivAt (fun x : ℝ => -Complex.exp (-s * (Real.log x : ℂ)))
        (s * Complex.exp ((-s - 1) * (Real.log t : ℂ))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hM_pos ht.1
    have hd_log : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
      (Real.hasDerivAt_log (ne_of_gt ht_pos)).ofReal_comp
    have hd_mul : HasDerivAt (fun x : ℝ => -s * (Real.log x : ℂ)) (-s * ((t⁻¹ : ℝ) : ℂ)) t :=
      hd_log.const_mul (-s)
    have hd_exp := hd_mul.cexp.fun_neg
    refine hd_exp.congr_deriv ?_
    have hexp_inv : Complex.exp (-((Real.log t : ℂ))) = ((t⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log ht_pos]
    have hsplit : (-s - 1) * (Real.log t : ℂ) = (-s * (Real.log t : ℂ)) + (-(Real.log t : ℂ)) := by ring
    rw [hsplit, Complex.exp_add, hexp_inv]
    ring
  have hcont : ContinuousOn (fun t : ℝ => s * Complex.exp ((-s - 1) * (Real.log t : ℂ))) (Set.uIcc a0 b0) := by
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)))
    exact Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le hM_pos ht.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
  have hg_eq : g k s = ∫ t in a0..b0, s * Complex.exp ((-s - 1) * (Real.log t : ℂ)) := by
    rw [hftc, ← hcpow_exp b0 (-s) (by linarith), ← hcpow_exp a0 (-s) hM_pos]
    simp only [g, a0, b0, Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one]
    ring
  rw [hg_eq]
  have hbound : ∀ t ∈ Set.Ioc a0 b0,
      ‖s * Complex.exp ((-s - 1) * (Real.log t : ℂ))‖ ≤ ‖s‖ * a0 ^ (-s.re - 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hM_pos (le_of_lt ht.1)
    rw [← hcpow_exp t (-s - 1) ht_pos, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre : (-s - 1 : ℂ).re = -s.re - 1 := by simp
    rw [hre]
    have hneg : -s.re - 1 ≤ 0 := by linarith
    have hrpow : t ^ (-s.re - 1) ≤ a0 ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos hM_pos (le_of_lt ht.1) hneg
    exact mul_le_mul_of_nonneg_left hrpow (norm_nonneg s)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a0) (b := b0) (C := ‖s‖ * a0 ^ (-s.re - 1))
    (f := fun t => s * Complex.exp ((-s - 1) * (Real.log t : ℂ)))
    (fun t ht => by
      rw [Set.uIoc_of_le hab] at ht
      exact hbound t ht)
  have hlen : |b0 - a0| = 1 := by simp [a0, b0]
  rw [hlen, mul_one] at hint
  exact hint

private lemma rpow_M_le_geom {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (M k : ℝ) ^ (-r) ≤ ((2 : ℝ) ^ (-r)) ^ k := by
  have hle : k ≤ 2 ^ (k + 1) := by
    calc
      k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self)
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbase_le : (2 : ℝ) ^ (-r) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hbase_pos : 0 < (2 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hM_eq : (M k : ℝ) ^ (-r) = ((2 : ℝ) ^ (-r)) ^ (2 ^ (k + 1)) := by
    unfold M
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hM_eq]
  exact pow_le_pow_of_le_one (le_of_lt hbase_pos) hbase_le hle

private lemma summable_g {s : ℂ} (hs : -1 < s.re) : Summable (fun k => g k s) := by
  have hr : 0 < s.re + 1 := by linarith
  have hlt1 : (2 : ℝ) ^ (-(s.re + 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : Summable (fun k : ℕ => ‖s‖ * ((2 : ℝ) ^ (-(s.re + 1))) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hlt1).mul_left ‖s‖
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom)
  calc
    ‖g k s‖ ≤ ‖s‖ * (M k : ℝ) ^ (-s.re - 1) := norm_g_le k hs
    _ = ‖s‖ * (M k : ℝ) ^ (-(s.re + 1)) := by ring_nf
    _ ≤ ‖s‖ * ((2 : ℝ) ^ (-(s.re + 1))) ^ k :=
      mul_le_mul_of_nonneg_left (rpow_M_le_geom hr k) (norm_nonneg s)

private noncomputable def F (s : ℂ) : ℂ := ∑' k : ℕ, g k s

private lemma differentiableOn_F : DifferentiableOn ℂ F {s : ℂ | -1 < s.re} := by
  intro s0 hs0
  let r : ℝ := (s0.re + 1) / 2
  have hr : 0 < r := by
    have hs0' : -1 < s0.re := hs0
    dsimp only [r]
    linarith
  let B : Set ℂ := Metric.ball s0 r
  have hlt1 : (2 : ℝ) ^ (-r) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let u : ℕ → ℝ := fun k => (‖s0‖ + r) * ((2 : ℝ) ^ (-r)) ^ k
  have hu : Summable u := (summable_geometric_of_lt_one (by positivity) hlt1).mul_left _
  have hbound : ∀ (k : ℕ) (w : ℂ), w ∈ B → ‖g k w‖ ≤ u k := by
    intro k w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_re : w.re + 1 ≥ r := by
      have h1 : |w.re - s0.re| ≤ ‖w - s0‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s0)
      have h2 := (abs_le.mp h1).1
      dsimp only [r] at hw ⊢
      linarith
    have hw_norm : ‖w‖ ≤ ‖s0‖ + r := by
      have := norm_le_norm_add_norm_sub' w s0
      linarith
    have hws : -1 < w.re := by linarith
    have hM1 : (1 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast M_pos k
    have hrpow_mono : (M k : ℝ) ^ (-w.re - 1) ≤ (M k : ℝ) ^ (-r) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    calc
      ‖g k w‖ ≤ ‖w‖ * (M k : ℝ) ^ (-w.re - 1) := norm_g_le k hws
      _ ≤ (‖s0‖ + r) * (M k : ℝ) ^ (-r) :=
        mul_le_mul hw_norm hrpow_mono (by positivity) (by positivity)
      _ ≤ (‖s0‖ + r) * ((2 : ℝ) ^ (-r)) ^ k :=
        mul_le_mul_of_nonneg_left (rpow_M_le_geom hr k) (by positivity)
  have hdiffB : DifferentiableOn ℂ F B :=
    differentiableOn_tsum_of_summable_norm hu (fun k => (differentiable_g k).differentiableOn)
      Metric.isOpen_ball hbound
  exact (hdiffB.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

private lemma partialSum_two_mul (s : ℂ) (k : ℕ) :
    partialSum a lam s (2 * k) = ∑ j ∈ Finset.range k, g j s := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    simp only [partialSum, Finset.sum_range_succ] at ih ⊢
    rw [ih]
    have h0 : (2 * k) % 2 = 0 := by omega
    have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
    have hd0 : (2 * k) / 2 = k := by omega
    have hd1 : (2 * k + 1) / 2 = k := by omega
    simp only [a, lam, h0, h1, hd0, hd1, ite_true, ite_false, g]
    ring

private lemma partialSum_two_mul_add_one (s : ℂ) (k : ℕ) :
    partialSum a lam s (2 * k + 1) = partialSum a lam s (2 * k) + (M k : ℂ) ^ (-s) := by
  unfold partialSum
  rw [Finset.sum_range_succ]
  have h0 : (2 * k) % 2 = 0 := by omega
  have hd0 : (2 * k) / 2 = k := by omega
  simp [a, lam, h0, hd0]

private lemma partialSum_tendsto_F {s : ℂ} (hs : 0 < s.re) :
    Tendsto (partialSum a lam s) atTop (𝓝 (F s)) := by
  have heven : Tendsto (fun k : ℕ => partialSum a lam s (2 * k)) atTop (𝓝 (F s)) := by
    simp_rw [partialSum_two_mul]
    exact (summable_g (by linarith)).hasSum.tendsto_sum_nat
  have hterm0 : Tendsto (fun k : ℕ => (M k : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlt1 : (2 : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hgeom : Tendsto (fun k : ℕ => ((2 : ℝ) ^ (-s.re)) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun _ => norm_nonneg _) (fun k => ?_)
    rw [norm_nat_cpow (M k) (M_pos k) (-s), Complex.neg_re]
    exact rpow_M_le_geom hs k
  have hodd : Tendsto (fun k : ℕ => partialSum a lam s (2 * k + 1)) atTop (𝓝 (F s)) := by
    simp_rw [partialSum_two_mul_add_one]
    simpa using heven.add hterm0
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := heven ε hε
  obtain ⟨N2, hN2⟩ := hodd ε hε
  refine ⟨2 * max N1 N2, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2k : n = 2 * k := by omega
    rw [h2k]
    exact hN1 k (by omega)
  · rw [hk]
    exact hN2 k (by omega)

private lemma partialSum_not_converge {s : ℂ} (hs : s.re < 0) :
    ¬ ∃ l, Tendsto (partialSum a lam s) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have heven : Tendsto (fun k : ℕ => partialSum a lam s (2 * k)) atTop (𝓝 l) :=
    hl.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩)
  have hodd : Tendsto (fun k : ℕ => partialSum a lam s (2 * k + 1)) atTop (𝓝 l) :=
    hl.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩)
  have hdiff : Tendsto (fun k : ℕ => partialSum a lam s (2 * k + 1) - partialSum a lam s (2 * k))
      atTop (𝓝 0) := by
    simpa using hodd.sub heven
  have hnorm0 : Tendsto (fun k : ℕ => ‖(M k : ℂ) ^ (-s)‖) atTop (𝓝 0) := by
    refine (tendsto_zero_iff_norm_tendsto_zero.mp hdiff).congr fun k => ?_
    rw [partialSum_two_mul_add_one, add_sub_cancel_left]
  have hge1 : ∀ k : ℕ, (1 : ℝ) ≤ ‖(M k : ℂ) ^ (-s)‖ := fun k => by
    rw [norm_nat_cpow (M k) (M_pos k) (-s), Complex.neg_re]
    exact Real.one_le_rpow (by exact_mod_cast M_pos k) (by linarith)
  have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm0 (Eventually.of_forall hge1)
  linarith

end OMA.Mo487947Disproof

open OMA.S_mo_487947 OMA.Mo487947Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487947.main) := by
  intro hmain
  have hno := hmain a lam 0 lam_pos lam_strictMono lam_rpow_tendsto
    (fun s hs => ⟨F s, partialSum_tendsto_F hs⟩)
    (fun s hs => partialSum_not_converge hs)
  apply hno
  refine ⟨{s : ℂ | -1 < s.re}, F, ?_, ?_, ?_, differentiableOn_F, fun s hs => partialSum_tendsto_F hs⟩
  · exact isOpen_lt continuous_const Complex.continuous_re
  · have hconv : Convex ℝ {s : ℂ | -1 < s.re} := by
      intro x hx y hy a b ha hb hab
      change -1 < x.re at hx
      change -1 < y.re at hy
      change -1 < (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · nlinarith
    exact hconv.isConnected ⟨0, by simp⟩
  · refine ⟨fun s hs => by simp only [Set.mem_setOf_eq] at hs ⊢; linarith, ?_⟩
    intro hsub
    have h0 : (0 : ℂ) ∈ {s : ℂ | (0 : ℝ) < s.re} := hsub (by simp)
    simp at h0

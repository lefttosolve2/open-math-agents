import OMAStatements.S_mo_220463

open OMA.S_mo_220463 Real Filter Topology

noncomputable def uu : ℝ := 3 - 2 * √2

lemma sqrt2_bounds : 1.41 < √2 ∧ √2 < 1.42 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

lemma uu_pos : 0 < uu := by
  have := sqrt2_bounds
  unfold uu; linarith [this.1, this.2]

lemma uu_lt_one : uu < 1 := by
  have := sqrt2_bounds
  unfold uu; linarith [this.1, this.2]

lemma uu_mul : uu * (3 + 2 * √2) = 1 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold uu; linear_combination (-4:ℝ) * h

lemma exists_int (n : ℕ) : ∃ x y : ℤ, uu ^ n = (x : ℝ) - (y : ℝ) * √2 := by
  induction n with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih =>
    obtain ⟨x, y, h⟩ := ih
    refine ⟨3 * x + 4 * y, 2 * x + 3 * y, ?_⟩
    have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    rw [pow_succ, h]
    unfold uu
    push_cast
    linear_combination (2 * (y:ℝ)) * h2

noncomputable def trm (i : ℕ) (t : ℝ) : ℝ := (1/2:ℝ)^i * Real.cos (uu^i * t)

lemma trm_cont (i : ℕ) : Continuous (trm i) := by
  unfold trm; fun_prop

lemma trm_bound (i : ℕ) (t : ℝ) : ‖trm i t‖ ≤ (1/2:ℝ)^i := by
  unfold trm
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (1/2)^i)]
  calc (1/2:ℝ)^i * |Real.cos (uu^i * t)| ≤ (1/2:ℝ)^i * 1 := by
        gcongr; exact Real.abs_cos_le_one _
    _ = (1/2:ℝ)^i := mul_one _

lemma integral_trm (i : ℕ) (T : ℝ) :
    ∫ t in (0:ℝ)..T, trm i t = (1/2:ℝ)^i * (Real.sin (uu^i * T) / uu^i) := by
  have hu : uu^i ≠ 0 := (pow_pos uu_pos i).ne'
  unfold trm
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hu]
  simp [integral_cos, div_eq_inv_mul]

lemma hasSum_int (T : ℝ) :
    HasSum (fun i => (1/2:ℝ)^i * (Real.sin (uu^i * T) / uu^i))
      (∫ t in (0:ℝ)..T, ∑' i, trm i t) := by
  have := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := 0) (b := T) (F := trm)
    (fun i _ => (1/2:ℝ)^i) (fun i => (trm_cont i).aestronglyMeasurable)
    (fun i => Filter.Eventually.of_forall (fun t _ => trm_bound i t))
    (Filter.Eventually.of_forall (fun t _ => summable_geometric_two))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun t _ =>
      (Summable.of_norm_bounded summable_geometric_two (fun i => trm_bound i t)).hasSum))
  simpa only [integral_trm] using this

lemma g_summable (T : ℝ) :
    Summable (fun i : ℕ => (1/2:ℝ)^i * (Real.sin (uu^i * T) / uu^i)) := (hasSum_int T).summable

lemma g_abs_le (i : ℕ) (T : ℝ) :
    |(1/2:ℝ)^i * (Real.sin (uu^i * T) / uu^i)| ≤ (1/2:ℝ)^i / uu^i := by
  have hu := pow_pos uu_pos i
  rw [abs_mul, abs_div, abs_of_pos hu, abs_of_pos (by positivity : (0:ℝ) < (1/2)^i), mul_div_assoc']
  gcongr
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

lemma qpow (i : ℕ) : (1/2:ℝ)^i / uu^i = ((3 + 2 * √2) / 2)^i := by
  rw [← div_pow]
  congr 1
  have := uu_pos
  field_simp
  linear_combination (-1:ℝ) * uu_mul

lemma lower (n : ℕ) :
    ((3 + 2 * √2) / 2)^n - (2/3) * ((3 + 2 * √2) / 2)^n ≤
    ∑' i : ℕ, (1/2:ℝ)^i * (Real.sin (uu^i * (π / (2 * uu^n))) / uu^i) := by
  set T := π / (2 * uu^n) with hT
  set Q : ℝ := (3 + 2 * √2) / 2 with hQ
  set g : ℕ → ℝ := fun i => (1/2:ℝ)^i * (Real.sin (uu^i * T) / uu^i) with hg
  have hs : Summable g := g_summable T
  have hun : 0 < uu^n := pow_pos uu_pos n
  have hsq := sqrt2_bounds
  have hQ2 : 2.9 ≤ Q := by rw [hQ]; linarith [hsq.1]
  have hnn : ∀ j : ℕ, 0 ≤ g (j + n) := by
    intro j
    have hj : uu^(j+n) * T = π / 2 * uu^j := by
      rw [hT, pow_add]; field_simp
    have hu1 : uu^j ≤ 1 := pow_le_one₀ uu_pos.le uu_lt_one.le
    have hu0 : 0 < uu^j := pow_pos uu_pos j
    have : 0 ≤ Real.sin (uu^(j+n) * T) := by
      rw [hj]
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · nlinarith [Real.pi_pos]
    simp only [hg]
    have : 0 < uu^(j+n) := pow_pos uu_pos _
    positivity
  have hgn : g n = Q^n := by
    have h1 : uu^n * T = π / 2 := by rw [hT]; field_simp
    simp only [hg]
    rw [h1, Real.sin_pi_div_two, ← qpow, mul_one_div]
  have htail : g n ≤ ∑' i, g (i + n) := by
    have hs' := (summable_nat_add_iff n).2 hs
    have := hs'.le_tsum 0 (fun j _ => hnn j)
    simpa using this
  have hhead : -∑ i ∈ Finset.range n, Q^i ≤ ∑ i ∈ Finset.range n, g i := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    have := g_abs_le i T
    rw [qpow] at this
    have := neg_abs_le (g i)
    simp only [hg] at *
    linarith
  have hgeom : ∑ i ∈ Finset.range n, Q^i ≤ (2/3) * Q^n := by
    have hQ1 : Q ≠ 1 := by linarith
    rw [geom_sum_eq hQ1, div_le_iff₀ (by linarith)]
    have : 0 < Q^n := by positivity
    nlinarith
  rw [← hs.sum_add_tsum_nat_add n]
  linarith

lemma mean_tendsto :
    Tendsto (fun T : ℝ => (1 / T) * ∑' i : ℕ, (1/2:ℝ)^i * (Real.sin (uu^i * T) / uu^i))
      atTop (𝓝 0) := by
  have key : Tendsto (fun T : ℝ => ∑' i : ℕ, (1 / T) * ((1/2:ℝ)^i * (Real.sin (uu^i * T) / uu^i)))
      atTop (𝓝 (∑' _i : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun i => (1/2:ℝ)^i)
      summable_geometric_two ?_ ?_
    · intro k
      have hu := pow_pos uu_pos k
      have h1 : Tendsto (fun T : ℝ => (1 / T) * ((1/2:ℝ)^k / uu^k)) atTop (𝓝 0) := by
        have := (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id
        simpa using this.mul_const ((1/2:ℝ)^k / uu^k)
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [eventually_gt_atTop 0] with T hT
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / T)]
      gcongr
      exact g_abs_le k T
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT k
      have hT0 : 0 < T := by linarith
      have hu := pow_pos uu_pos k
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / T), Real.norm_eq_abs,
        abs_mul, abs_div, abs_of_pos hu, abs_of_pos (by positivity : (0:ℝ) < (1/2)^k)]
      have hs : |Real.sin (uu^k * T)| ≤ uu^k * T := by
        have := Real.abs_sin_le_abs (x := uu^k * T)
        rwa [abs_of_pos (by positivity : 0 < uu^k * T)] at this
      have h2 : |Real.sin (uu^k * T)| / uu^k ≤ T := by
        rw [div_le_iff₀ hu]; linarith
      calc 1 / T * ((1/2:ℝ)^k * (|Real.sin (uu^k * T)| / uu^k))
          ≤ 1 / T * ((1/2:ℝ)^k * T) := by gcongr
        _ = (1/2:ℝ)^k := by field_simp
  simpa [tsum_mul_left] using key

theorem OMA.solution : type_of% @OMA.S_mo_220463.main := by
  choose x y hxy using exists_int
  have hF : ∀ t : ℝ, (∑' i : ℕ, (1/2:ℝ)^i * Real.cos ((x i : ℝ) * (1 * t) - (y i : ℝ) * (√2 * t)))
      = ∑' i, trm i t := by
    intro t
    refine tsum_congr (fun i => ?_)
    unfold trm
    congr 2
    have := hxy i
    calc (x i : ℝ) * (1 * t) - (y i : ℝ) * (√2 * t) = ((x i : ℝ) - (y i : ℝ) * √2) * t := by ring
      _ = uu^i * t := by rw [← this]
  refine ⟨1, √2, fun a b => ∑' i : ℕ, (1/2:ℝ)^i * Real.cos ((x i : ℝ) * a - (y i : ℝ) * b),
    one_pos, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro k₁ k₂ hk
    have hk2 : k₂ = 0 := by
      by_contra hne
      have hne' : (k₂ : ℝ) ≠ 0 := by exact_mod_cast hne
      apply irrational_sqrt_two
      refine ⟨-(k₁ : ℚ) / k₂, ?_⟩
      push_cast
      field_simp
      linarith
    subst hk2
    refine ⟨?_, rfl⟩
    simp at hk
    exact_mod_cast hk
  · refine continuous_tsum (u := fun i => (1/2:ℝ)^i) (fun i => ?_) summable_geometric_two ?_
    · fun_prop
    · intro i p
      have : ‖(1/2:ℝ)^i * Real.cos ((x i : ℝ) * p.1 - (y i : ℝ) * p.2)‖ ≤ (1/2:ℝ)^i := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (1/2)^i)]
        calc (1/2:ℝ)^i * |Real.cos ((x i : ℝ) * p.1 - (y i : ℝ) * p.2)| ≤ (1/2:ℝ)^i * 1 := by
              gcongr; exact Real.abs_cos_le_one _
          _ = (1/2:ℝ)^i := mul_one _
      exact this
  · intro a b
    constructor
    · refine tsum_congr (fun i => ?_)
      congr 1
      have := Real.cos_add_int_mul_two_pi ((x i : ℝ) * a - (y i : ℝ) * b) (x i)
      rw [← this]; congr 1; ring
    · refine tsum_congr (fun i => ?_)
      congr 1
      have := Real.cos_add_int_mul_two_pi ((x i : ℝ) * a - (y i : ℝ) * b) (-y i)
      rw [← this]; congr 1; push_cast; ring
  · simp only [hF]
    have : ∀ T : ℝ, (1 / T) * ∫ t in (0:ℝ)..T, ∑' i, trm i t
        = (1 / T) * ∑' i : ℕ, (1/2:ℝ)^i * (Real.sin (uu^i * T) / uu^i) := by
      intro T; rw [(hasSum_int T).tsum_eq]
    simp only [this]
    exact mean_tendsto
  · intro M
    simp only [hF]
    set Q : ℝ := (3 + 2 * √2) / 2 with hQ
    have hsq := sqrt2_bounds
    have hQ2 : 2.9 ≤ Q := by rw [hQ]; linarith [hsq.1]
    have hQu : uu * Q = 1 / 2 := by rw [hQ]; linear_combination (1/2:ℝ) * uu_mul
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (18 * max M 0) (show 1 < Q / 2 by linarith)
    have hun : 0 < uu^n := pow_pos uu_pos n
    refine ⟨π / (2 * uu^n), by positivity, ?_⟩
    set T := π / (2 * uu^n) with hT
    have hT0 : 0 < T := by positivity
    have hI : ∫ t in (0:ℝ)..T, ∑' i, trm i t = ∑' i : ℕ, (1/2:ℝ)^i * (Real.sin (uu^i * T) / uu^i) :=
      ((hasSum_int T).tsum_eq).symm
    have hlow := lower n
    have hQn : 0 < Q^n := by positivity
    have hA : Q^n / 3 ≤ ∫ t in (0:ℝ)..T, ∑' i, trm i t := by
      rw [hI]; linarith
    have hper : periodogram (fun t => ((∑' i, trm i t : ℝ) : ℂ)) 0 T
        = (1 / T) * (∫ t in (0:ℝ)..T, ∑' i, trm i t)^2 := by
      unfold periodogram
      simp only [Complex.ofReal_zero, zero_mul, mul_zero, neg_zero, Complex.exp_zero, mul_one]
      rw [intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hper]
    have hsq2 : (Q^n / 3)^2 ≤ (∫ t in (0:ℝ)..T, ∑' i, trm i t)^2 := by
      apply pow_le_pow_left₀ (by positivity) hA
    have hTle : T ≤ 2 / uu^n := by
      rw [hT, div_le_div_iff₀ (by positivity) hun]
      nlinarith [Real.pi_lt_four, hun]
    have h1 : uu^n / 2 ≤ 1 / T := by
      rw [div_le_div_iff₀ (by norm_num) hT0]
      calc uu^n * T ≤ uu^n * (2 / uu^n) := by gcongr
        _ = 2 := by field_simp
        _ = 1 * 2 := by ring
    have h3 : (uu^n / 2) * (Q^n / 3)^2 = (Q/2)^n / 18 := by
      have : uu^n * Q^n = (1/2)^n := by rw [← mul_pow, hQu]
      calc (uu^n / 2) * (Q^n / 3)^2 = (uu^n * Q^n) * Q^n / 18 := by ring
        _ = (1/2)^n * Q^n / 18 := by rw [this]
        _ = (Q/2)^n / 18 := by rw [← mul_pow, one_div_mul_eq_div]
    have h4 : (uu^n / 2) * (Q^n / 3)^2 ≤ (1 / T) * (∫ t in (0:ℝ)..T, ∑' i, trm i t)^2 := by
      calc (uu^n / 2) * (Q^n / 3)^2 ≤ (1 / T) * (Q^n / 3)^2 := by gcongr
        _ ≤ _ := by gcongr
    have h5 : M < (Q/2)^n / 18 := by
      have : M ≤ max M 0 := le_max_left _ _
      linarith
    linarith

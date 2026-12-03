import OMAStatements.S_arxiv_2511_15635

namespace OMA.X_arxiv_2511_15635
open Filter Topology Polynomial

theorem divergence (p : ℕ → ℕ) (hinj : Function.Injective p) (α : ℝ) (hα : 0 < α)
    (hprime : ∀ q ∈ Set.range p, q.Prime) (θ : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hsub : {s : ℂ | 1 ≤ s.re} ⊆ U) (hdiff : DifferentiableOn ℂ θ U)
    (hid : ∀ s : ℂ, 1 < s.re →
      ∑' q : Set.range p, ((q : ℕ) : ℂ) ^ (-s) = (α : ℂ) * Complex.log (1 / (s - 1)) + θ s) :
    ¬ Summable (fun i => 1 / (p i : ℝ)) := by
  intro hsum
  have hsum' : Summable (fun q : Set.range p => 1 / ((q : ℕ) : ℝ)) := by
    have e := Equiv.ofInjective p hinj
    rw [← (Equiv.ofInjective p hinj).summable_iff]
    simpa [Function.comp_def] using hsum
  set S := ∑' q : Set.range p, 1 / ((q : ℕ) : ℝ)
  have bound : ∀ s : ℝ, 1 < s → ‖∑' q : Set.range p, ((q : ℕ) : ℂ) ^ (-(s : ℂ))‖ ≤ S := by
    intro s hs
    have hnorm : ∀ q : Set.range p, ‖((q : ℕ) : ℂ) ^ (-(s : ℂ))‖ ≤ 1 / ((q : ℕ) : ℝ) := by
      intro q
      have hq : 2 ≤ (q : ℕ) := (hprime q q.2).two_le
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]
      simp only [Complex.neg_re, Complex.ofReal_re]
      rw [one_div, ← Real.rpow_neg_one]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by linarith)
    have hs1 : Summable (fun q : Set.range p => ‖((q : ℕ) : ℂ) ^ (-(s : ℂ))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm hsum'
    exact (norm_tsum_le_tsum_norm hs1).trans (hs1.tsum_le_tsum hnorm hsum')
  have h1U : (1 : ℂ) ∈ U := hsub (by simp)
  have hcont : ContinuousAt θ 1 :=
    (hdiff.differentiableAt (hU.mem_nhds h1U)).continuousAt
  obtain ⟨η, hη, hηb⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
  set M := (S + ‖θ 1‖ + 2) / α
  set δ := min (η / 2) (Real.exp (-M))
  have hδ : 0 < δ := lt_min (by linarith) (Real.exp_pos _)
  have hδη : δ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hlog : M ≤ Real.log (1 / δ) := by
    rw [one_div, Real.log_inv]
    have : Real.log δ ≤ -M := by
      rw [← Real.log_exp (-M)]
      exact Real.log_le_log hδ (min_le_right _ _)
    linarith
  have hs : 1 < ((1 + δ : ℝ) : ℂ).re := by simp; linarith
  have hids := hid _ hs
  have hb := bound (1 + δ) (by linarith)
  rw [hids] at hb
  have hsub1 : ((1 + δ : ℝ) : ℂ) - 1 = ((δ : ℝ) : ℂ) := by push_cast; ring
  rw [hsub1, show (1 : ℂ) / ((δ : ℝ) : ℂ) = ((1 / δ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (by positivity)] at hb
  have hθ : dist (θ ((1 + δ : ℝ) : ℂ)) (θ 1) < 1 := by
    apply hηb
    rw [Complex.dist_eq]
    push_cast
    simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    exact hδη
  have hθn : ‖θ ((1 + δ : ℝ) : ℂ)‖ < ‖θ 1‖ + 1 := by
    have := norm_le_norm_add_norm_sub' (θ ((1 + δ : ℝ) : ℂ)) (θ 1)
    rw [dist_eq_norm] at hθ
    linarith
  set z := θ ((1 + δ : ℝ) : ℂ)
  have hre : α * Real.log (1 / δ) + z.re ≤ S := by
    have h := (Complex.re_le_norm _).trans hb
    simpa using h
  have hzre : -‖z‖ ≤ z.re := by
    have := Complex.abs_re_le_norm z
    rw [abs_le] at this
    linarith [this.1]
  have hM : α * M = S + ‖θ 1‖ + 2 := by
    simp only [M]; field_simp
  have : α * M ≤ α * Real.log (1 / δ) := mul_le_mul_of_nonneg_left hlog hα.le
  linarith


theorem ratio_lim (f g : ℝ[X]) (hf : f.Monic) (hg : g.Monic) (hdeg : g.natDegree = f.natDegree + 1) :
    Tendsto (fun t => (X * f).eval t / g.eval t) atTop (𝓝 1) := by
  have hXf : (X * f).Monic := monic_X.mul hf
  have hd : (X * f).degree = g.degree := by
    rw [degree_eq_natDegree hXf.ne_zero, degree_eq_natDegree hg.ne_zero, hdeg,
      natDegree_mul X_ne_zero hf.ne_zero, natDegree_X, add_comm]
  have := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq (X * f) g hd
  rwa [hXf.leadingCoeff, hg.leadingCoeff, div_one] at this

end OMA.X_arxiv_2511_15635

open Filter Topology Polynomial OMA.X_arxiv_2511_15635 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_15635.main := by
  intro p hinj ⟨α, hα, hreg⟩ f g hf hg hdeg hg0
  obtain ⟨_, hprime, θ, U, hU, hsub, hdiff, hid⟩ := hreg
  have hdiv := divergence p hinj α hα hprime θ U hU hsub hdiff hid
  have hp_tend : Tendsto (fun i => (p i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hinj.nat_tendsto_atTop
  have hr := (ratio_lim f g hf hg hdeg).comp hp_tend
  have hev : ∀ᶠ i in atTop, (3 : ℝ) ≤ p i ∧
      (X * f).eval (p i : ℝ) / g.eval (p i : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 2 :=
    (hp_tend.eventually (eventually_ge_atTop 3)).and
      (hr.eventually (Ioo_mem_nhds (by norm_num) (by norm_num)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  set x : ℕ → ℝ := fun i => f.eval (p i : ℝ) / g.eval (p i : ℝ) with hx
  have hxb : ∀ i ≥ N, 1 / (2 * (p i : ℝ)) ≤ x i ∧ x i ≤ 2 / 3 := by
    intro i hi
    obtain ⟨h3, h1, h2⟩ := hN i hi
    have hpos : (0 : ℝ) < p i := by linarith
    have e : (X * f).eval (p i : ℝ) / g.eval (p i : ℝ) = (p i : ℝ) * x i := by
      simp only [hx, eval_mul, eval_X]; ring
    rw [e] at h1 h2
    constructor
    · rw [div_le_iff₀ (by positivity)]; nlinarith
    · have : x i < 2 / (p i : ℝ) := by rw [lt_div_iff₀ hpos]; linarith
      have : 2 / (p i : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
      linarith
  -- partial sums of 1/(2 p_i) over Ico N k tend to infinity
  have hnn : ∀ i, 0 ≤ 1 / (p i : ℝ) := fun i => by positivity
  have hT0 := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp hdiv
  set T : ℕ → ℝ := fun k => ∑ i ∈ Finset.Ico N k, 1 / (2 * (p i : ℝ)) with hT
  have hTlim : Tendsto T atTop atTop := by
    have h2 : Tendsto (fun k => (∑ i ∈ Finset.range k, 1 / (p i : ℝ) -
        ∑ i ∈ Finset.range N, 1 / (p i : ℝ)) / 2) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ hT0).atTop_div_const (by norm_num)
    apply h2.congr'
    filter_upwards [eventually_ge_atTop N] with k hk
    simp only [hT]
    rw [Finset.sum_Ico_eq_sub _ hk]
    rw [sub_div, Finset.sum_div, Finset.sum_div]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> field_simp
  set C := ∏ i ∈ Finset.range N, (1 - x i)
  have hexp : Tendsto (fun k => |C| * Real.exp (-T k)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hTlim)
    simpa using this.const_mul |C|
  apply squeeze_zero_norm' _ hexp
  filter_upwards [eventually_ge_atTop N] with k hk
  rw [← Finset.prod_range_mul_prod_Ico _ hk, norm_mul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hnonneg : ∀ i ∈ Finset.Ico N k, 0 ≤ 1 - x i := by
    intro i hi; have := (hxb i (Finset.mem_Ico.mp hi).1).2; linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg hnonneg), hT]
  simp only
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod hnonneg
  intro i hi
  have hb := (hxb i (Finset.mem_Ico.mp hi).1).1
  have := Real.add_one_le_exp (-x i)
  have : Real.exp (-x i) ≤ Real.exp (-(1 / (2 * (p i : ℝ)))) := Real.exp_le_exp.mpr (by linarith)
  linarith

import OMAStatements.S_arxiv_2111_02285

namespace OMA.X_arxiv_2111_02285

open OMA.S_arxiv_2111_02285 Filter Set
open scoped Topology

lemma isOpen_poleFree (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (ht : Tendsto e atTop atTop) :
    IsOpen (poleFree e) := by
  have hp : IsProperMap (fun n : ℕ => -(e n : ℂ)) := by
    apply isProperMap_iff_tendsto_cocompact.mpr
    refine ⟨continuous_of_discreteTopology, ?_⟩
    rw [cocompact_eq_cofinite ℕ, Nat.cofinite_eq_atTop, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    convert ht using 1
    ext n
    simp [Real.norm_eq_abs, abs_of_pos (he n)]
  exact hp.isClosed_range.isOpen_compl

lemma uniform_ratio (t R : ℝ) (z : ℂ) (hR : 0 < R) (ht : 2 * R < t) (hz : ‖z‖ < R) :
    ‖(t : ℂ) / (z + (t : ℂ))‖ ≤ 2 := by
  have hp : 0 < t := by linarith
  have hnorm : t ≤ ‖z + (t : ℂ)‖ + ‖z‖ := by
    simpa [Real.norm_eq_abs, abs_of_pos hp] using norm_sub_le (z + (t : ℂ)) z
  have hden : 0 < ‖z + (t : ℂ)‖ := by linarith
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  exact (div_le_iff₀ hden).mpr (by linarith)

lemma half_ratio (t : ℝ) (z : ℂ) (ht : 0 < t) (hz : 0 < z.re) :
    ‖(t : ℂ) / (z + (t : ℂ))‖ ≤ 1 := by
  have hnorm : z.re + t ≤ ‖z + (t : ℂ)‖ := by
    simpa using Complex.re_le_norm (z + (t : ℂ))
  have hden : 0 < ‖z + (t : ℂ)‖ := by linarith
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  exact (div_le_iff₀ hden).mpr (by linarith)

lemma exp_half_norm (u : ℝ) (z : ℂ) (hu : 0 ≤ u) (hz : 0 < z.re) :
    ‖Complex.exp (-(u : ℂ) * z)‖ ≤ 1 := by
  rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg hu hz.le)

end OMA.X_arxiv_2111_02285

open OMA.S_arxiv_2111_02285 OMA.X_arxiv_2111_02285 Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_02285.main := by
  intro I _ eigen a left right hpositive hlim hend hinner houter
  have hOpen := isOpen_poleFree eigen hpositive hlim
  have hden (n : ℕ) (s : ℂ) (hs : s ∈ poleFree eigen) : s + (eigen n : ℂ) ≠ 0 := by
    intro hz
    exact hs ⟨n, by linear_combination -hz⟩
  have hterm (k : I) (n : ℕ) : DifferentiableOn ℂ (spectralTerm eigen a k n) (poleFree eigen) :=
    (differentiableOn_const _).mul
      ((differentiableOn_const _).div (differentiableOn_id.add (differentiableOn_const _)) (hden n))
  have hunif (k : I) (R : ℝ) (hR : 0 < R) :
      TendstoUniformlyOn (fun N s => ∑ n ∈ Finset.range N, spectralTerm eigen a k n s)
        (fun s => ∑' n, spectralTerm eigen a k n s) atTop (Metric.ball 0 R ∩ poleFree eigen) := by
    apply tendstoUniformlyOn_tsum_nat_eventually ((hinner k).mul_left 2)
    filter_upwards [hlim.eventually_gt_atTop (2 * R)] with n hn s hs
    have h := uniform_ratio (eigen n) R s hR hn (by simpa [Metric.mem_ball] using hs.1)
    rw [spectralTerm, norm_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg (a k n))).trans_eq (mul_comm _ _)
  have hdiff (k : I) :
      DifferentiableOn ℂ (fun s => ∑' n, spectralTerm eigen a k n s) (poleFree eigen) := by
    intro s hs
    let R := ‖s‖ + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hopenR : IsOpen (Metric.ball (0 : ℂ) R ∩ poleFree eigen) := Metric.isOpen_ball.inter hOpen
    have hsR : s ∈ Metric.ball (0 : ℂ) R ∩ poleFree eigen := by
      refine ⟨?_, hs⟩
      simp [Metric.mem_ball, R]
    have hdiffR := (hunif k R hR).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun N => DifferentiableOn.fun_sum fun n _ =>
        (hterm k n).mono Set.inter_subset_right) hopenR
    exact (hdiffR.differentiableAt (hopenR.mem_nhds hsR)).differentiableWithinAt
  refine ⟨hunif, hdiff, ?_⟩
  have hopenH : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsub : {s : ℂ | 0 < s.re} ⊆ poleFree eigen := by
    rintro s hs ⟨n, rfl⟩
    have : 0 < (- (eigen n : ℂ)).re := hs
    simp only [Complex.neg_re, Complex.ofReal_re] at this
    linarith [hpositive n]
  apply DifferentiableOn.analyticOnNhd _ hopenH
  refine Complex.differentiableOn_tsum_of_summable_norm (houter.mul_left 2) ?_ hopenH ?_
  · intro k
    have he (u : ℝ) : DifferentiableOn ℂ (fun s : ℂ => Complex.exp (-(u : ℂ) * s))
        {s : ℂ | 0 < s.re} := ((differentiableOn_const _).mul differentiableOn_id).cexp
    exact ((he (left k)).sub (he (right k))).mul ((hdiff k).mono hsub)
  · intro k s hs
    have hsre : 0 < s.re := hs
    have hL := exp_half_norm (left k) s (hend k).1 hsre
    have hR := exp_half_norm (right k) s (hend k).2 hsre
    have hweights : ‖Complex.exp (-(left k : ℂ) * s) - Complex.exp (-(right k : ℂ) * s)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    have hn (n : ℕ) : ‖spectralTerm eigen a k n s‖ ≤ ‖a k n‖ := by
      rw [spectralTerm, norm_mul, Complex.norm_real]
      exact mul_le_of_le_one_right (norm_nonneg _) (half_ratio _ _ (hpositive n) hsre)
    have hsn : Summable (fun n => ‖spectralTerm eigen a k n s‖) :=
      ((hinner k).of_norm_bounded hn).norm
    have htsum : ‖∑' n, spectralTerm eigen a k n s‖ ≤ ∑' n, ‖a k n‖ :=
      (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hn (hinner k))
    rw [norm_mul]
    exact mul_le_mul hweights htsum (norm_nonneg _) (by norm_num)

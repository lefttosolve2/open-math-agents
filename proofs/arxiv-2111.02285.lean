import OMAStatements.S_arxiv_2111_02285
import Mathlib

open OMA.S_arxiv_2111_02285 Filter Set
open scoped Topology

private lemma isOpen_poleFree (eigenvalue : ℕ → ℝ) (heig_tendsto : Tendsto eigenvalue atTop atTop) :
    IsOpen (poleFree eigenvalue) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp heig_tendsto) (‖z‖ + 1)
  let U : Set ℂ := Metric.ball z (1 / 2) ∩ ⋂ n ∈ Finset.range N, ({-(eigenvalue n : ℂ)} : Set ℂ)ᶜ
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_biInter_finset fun n _ => isClosed_singleton.isOpen_compl)
  have hzU : z ∈ U := by
    refine ⟨Metric.mem_ball_self (by norm_num), ?_⟩
    simp only [mem_iInter, mem_compl_iff, mem_singleton_iff]
    intro n _ hEq
    exact hz ⟨n, hEq.symm⟩
  have hU_sub : U ⊆ poleFree eigenvalue := by
    rintro w ⟨hw_ball, hw_inter⟩ ⟨n, rfl⟩
    by_cases hn : n < N
    · simp only [mem_iInter, mem_compl_iff, mem_singleton_iff] at hw_inter
      exact hw_inter n (Finset.mem_range.mpr hn) rfl
    · have hle : ‖z‖ + 1 ≤ eigenvalue n := hN n (Nat.le_of_not_lt hn)
      have hnorm : ‖-(eigenvalue n : ℂ)‖ = |eigenvalue n| := by
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have hdist : ‖-(eigenvalue n : ℂ) - z‖ < 1 / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
      have hsub : ‖-(eigenvalue n : ℂ)‖ - ‖z‖ ≤ ‖-(eigenvalue n : ℂ) - z‖ :=
        norm_sub_norm_le _ _
      have habs : eigenvalue n ≤ |eigenvalue n| := le_abs_self _
      linarith
  exact Filter.mem_of_superset (hU_open.mem_nhds hzU) hU_sub

private lemma spectralTerm_norm_le_of_ball {I : Type*} (eigenvalue : ℕ → ℝ) (a : I → ℕ → ℝ)
    (heig_pos : ∀ n, 0 < eigenvalue n) (R : ℝ) (k : I) (n : ℕ) (s : ℂ)
    (hs : s ∈ Metric.ball (0 : ℂ) R) (hn : 2 * R ≤ eigenvalue n) :
    ‖spectralTerm eigenvalue a k n s‖ ≤ 2 * ‖a k n‖ := by
  have hs_norm : ‖s‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hs
  have hpos : 0 < eigenvalue n := heig_pos n
  have hden : eigenvalue n / 2 ≤ ‖s + (eigenvalue n : ℂ)‖ := by
    have h1 : ‖(eigenvalue n : ℂ)‖ - ‖-s‖ ≤ ‖(eigenvalue n : ℂ) - (-s)‖ :=
      norm_sub_norm_le _ _
    have h2 : ‖(eigenvalue n : ℂ)‖ = eigenvalue n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have h3 : (eigenvalue n : ℂ) - (-s) = s + (eigenvalue n : ℂ) := by ring
    rw [h2, norm_neg, h3] at h1
    linarith
  have hden_pos : 0 < ‖s + (eigenvalue n : ℂ)‖ := by linarith
  have hfrac : ‖(eigenvalue n : ℂ) / (s + (eigenvalue n : ℂ))‖ ≤ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_le_iff₀ hden_pos]
    linarith
  calc ‖spectralTerm eigenvalue a k n s‖
      = ‖(a k n : ℂ)‖ * ‖(eigenvalue n : ℂ) / (s + (eigenvalue n : ℂ))‖ := by
        simp [spectralTerm]
    _ = ‖a k n‖ * ‖(eigenvalue n : ℂ) / (s + (eigenvalue n : ℂ))‖ := by
        rw [Complex.norm_real]
    _ ≤ ‖a k n‖ * 2 := mul_le_mul_of_nonneg_left hfrac (norm_nonneg _)
    _ = 2 * ‖a k n‖ := mul_comm _ _

private lemma spectralTerm_norm_le_of_re_pos {I : Type*} (eigenvalue : ℕ → ℝ) (a : I → ℕ → ℝ)
    (heig_pos : ∀ n, 0 < eigenvalue n) (k : I) (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖spectralTerm eigenvalue a k n s‖ ≤ ‖a k n‖ := by
  have hpos : 0 < eigenvalue n := heig_pos n
  have hre : eigenvalue n ≤ (s + (eigenvalue n : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hden : eigenvalue n ≤ ‖s + (eigenvalue n : ℂ)‖ :=
    hre.trans (Complex.re_le_norm _)
  have hden_pos : 0 < ‖s + (eigenvalue n : ℂ)‖ := lt_of_lt_of_le hpos hden
  have hfrac : ‖(eigenvalue n : ℂ) / (s + (eigenvalue n : ℂ))‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_le_one hden_pos]
    exact hden
  calc ‖spectralTerm eigenvalue a k n s‖
      = ‖a k n‖ * ‖(eigenvalue n : ℂ) / (s + (eigenvalue n : ℂ))‖ := by
        simp [spectralTerm]
    _ ≤ ‖a k n‖ * 1 := mul_le_mul_of_nonneg_left hfrac (norm_nonneg _)
    _ = ‖a k n‖ := mul_one _

private lemma part1 {I : Type*} (eigenvalue : ℕ → ℝ) (a : I → ℕ → ℝ)
    (heig_pos : ∀ n, 0 < eigenvalue n) (heig_tendsto : Tendsto eigenvalue atTop atTop)
    (ha_sum : ∀ k, Summable (fun n => ‖a k n‖))
    (k : I) (R : ℝ) (_ : 0 < R) :
    TendstoUniformlyOn (fun N s => ∑ n ∈ Finset.range N, spectralTerm eigenvalue a k n s)
      (fun s => ∑' n, spectralTerm eigenvalue a k n s) atTop
      (Metric.ball 0 R ∩ poleFree eigenvalue) := by
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp heig_tendsto) (2 * R)
  have hsum_norm : Summable (fun n => 2 * ‖a k n‖) := (ha_sum k).mul_left 2
  have hsum_s : ∀ s ∈ Metric.ball (0 : ℂ) R ∩ poleFree eigenvalue,
      Summable (fun n => ‖spectralTerm eigenvalue a k n s‖) := by
    intro s hs
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_nat_add_iff N₀).mpr hsum_norm)
    exact spectralTerm_norm_le_of_ball eigenvalue a heig_pos R k (n + N₀) s hs.1
      (hN₀ (n + N₀) (Nat.le_add_left N₀ n))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend : Tendsto (fun N => ∑' n, 2 * ‖a k (n + N)‖) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun n => 2 * ‖a k n‖)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  filter_upwards [Filter.eventually_ge_atTop (max N₀ N₁)] with N hN s hs
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hss : Summable (fun n => spectralTerm eigenvalue a k n s) :=
    (hsum_s s hs).of_norm
  have htail_eq :
      (∑' n, spectralTerm eigenvalue a k n s) -
        ∑ n ∈ Finset.range N, spectralTerm eigenvalue a k n s =
        ∑' n, spectralTerm eigenvalue a k (n + N) s :=
    (eq_sub_of_add_eq' (hss.sum_add_tsum_nat_add N)).symm
  have h1 : Summable (fun n => ‖spectralTerm eigenvalue a k (n + N) s‖) :=
    (summable_nat_add_iff N).mpr (hsum_s s hs)
  have h2 : Summable (fun n => 2 * ‖a k (n + N)‖) :=
    (summable_nat_add_iff N).mpr hsum_norm
  have hle : ∀ n, ‖spectralTerm eigenvalue a k (n + N) s‖ ≤ 2 * ‖a k (n + N)‖ :=
    fun n => spectralTerm_norm_le_of_ball eigenvalue a heig_pos R k (n + N) s hs.1
      (hN₀ (n + N) (by omega))
  have htail_norm :
      ‖∑' n, spectralTerm eigenvalue a k (n + N) s‖ ≤ ∑' n, 2 * ‖a k (n + N)‖ :=
    le_trans (norm_tsum_le_tsum_norm h1) (hasSum_le hle h1.hasSum h2.hasSum)
  have hlt : ∑' n, 2 * ‖a k (n + N)‖ < ε := by
    have hdist := hN₁ N hN1
    have hnn : 0 ≤ ∑' n, 2 * ‖a k (n + N)‖ :=
      tsum_nonneg fun n => mul_nonneg (by norm_num) (norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
    exact hdist
  rw [dist_eq_norm, htail_eq]
  exact lt_of_le_of_lt htail_norm hlt

private lemma part2 {I : Type*} (eigenvalue : ℕ → ℝ) (a : I → ℕ → ℝ)
    (heig_pos : ∀ n, 0 < eigenvalue n) (heig_tendsto : Tendsto eigenvalue atTop atTop)
    (ha_sum : ∀ k, Summable (fun n => ‖a k n‖)) (k : I) :
    DifferentiableOn ℂ (fun s => ∑' n, spectralTerm eigenvalue a k n s) (poleFree eigenvalue) := by
  have hpf_open : IsOpen (poleFree eigenvalue) := isOpen_poleFree eigenvalue heig_tendsto
  intro z hz
  let R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by dsimp only [R]; linarith [norm_nonneg z]
  let U : Set ℂ := Metric.ball 0 R ∩ poleFree eigenvalue
  have hU_open : IsOpen U := Metric.isOpen_ball.inter hpf_open
  have hzU : z ∈ U := ⟨by simp [R, Metric.mem_ball], hz⟩
  have hunif : TendstoLocallyUniformlyOn
      (fun N s => ∑ n ∈ Finset.range N, spectralTerm eigenvalue a k n s)
      (fun s => ∑' n, spectralTerm eigenvalue a k n s) atTop U :=
    (part1 eigenvalue a heig_pos heig_tendsto ha_sum k R hR).tendstoLocallyUniformlyOn
  have hdiff_partial : ∀ N, DifferentiableOn ℂ
      (fun s => ∑ n ∈ Finset.range N, spectralTerm eigenvalue a k n s) U := by
    intro N
    refine DifferentiableOn.fun_sum fun n _ => ?_
    refine (differentiableOn_const _).mul ?_
    refine (differentiableOn_const _).div (differentiableOn_id.add (differentiableOn_const _)) ?_
    intro s hs hzero
    apply hs.2
    exact ⟨n, (eq_neg_of_add_eq_zero_left hzero).symm⟩
  have hdiffU := hunif.differentiableOn (Eventually.of_forall hdiff_partial) hU_open
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hzU)).differentiableWithinAt

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_02285.main := by
  intro I _ eigenvalue a left right heig_pos heig_tendsto hlr ha_sum ha_tsum
  refine ⟨part1 eigenvalue a heig_pos heig_tendsto ha_sum,
    part2 eigenvalue a heig_pos heig_tendsto ha_sum, ?_⟩
  let H : Set ℂ := {s | 0 < s.re}
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hH_sub : H ⊆ poleFree eigenvalue := by
    rintro s hs ⟨n, rfl⟩
    have hre : (-(eigenvalue n : ℂ)).re = -eigenvalue n := by simp
    have : 0 < -eigenvalue n := hre ▸ hs
    linarith [heig_pos n]
  have hdiffH : DifferentiableOn ℂ (fun s => ∑' k,
      (Complex.exp (-(left k : ℂ) * s) - Complex.exp (-(right k : ℂ) * s)) *
        (∑' n, spectralTerm eigenvalue a k n s)) H := by
    refine Complex.differentiableOn_tsum_of_summable_norm (ha_tsum.mul_left 2) (fun k => ?_)
      hH_open (fun k s hs => ?_)
    · have hexp : Differentiable ℂ
          (fun s => Complex.exp (-(left k : ℂ) * s) - Complex.exp (-(right k : ℂ) * s)) :=
        ((differentiable_id.const_mul _).cexp).sub ((differentiable_id.const_mul _).cexp)
      exact hexp.differentiableOn.mul
        ((part2 eigenvalue a heig_pos heig_tendsto ha_sum k).mono hH_sub)
    · have hs_re : 0 < s.re := hs
      have hleft_norm : ‖Complex.exp (-(left k : ℂ) * s)‖ ≤ 1 := by
        rw [Complex.norm_exp]
        have hle : (-(left k : ℂ) * s).re ≤ 0 := by
          simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
            Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
          nlinarith [(hlr k).1, hs_re]
        exact Real.exp_le_one_iff.mpr hle
      have hright_norm : ‖Complex.exp (-(right k : ℂ) * s)‖ ≤ 1 := by
        rw [Complex.norm_exp]
        have hle : (-(right k : ℂ) * s).re ≤ 0 := by
          simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
            Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
          nlinarith [(hlr k).2, hs_re]
        exact Real.exp_le_one_iff.mpr hle
      have hdiff_norm :
          ‖Complex.exp (-(left k : ℂ) * s) - Complex.exp (-(right k : ℂ) * s)‖ ≤ 2 := by
        calc ‖Complex.exp (-(left k : ℂ) * s) - Complex.exp (-(right k : ℂ) * s)‖
            ≤ ‖Complex.exp (-(left k : ℂ) * s)‖ + ‖Complex.exp (-(right k : ℂ) * s)‖ :=
              norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add hleft_norm hright_norm
          _ = 2 := by norm_num
      have hinner_norm : ‖∑' n, spectralTerm eigenvalue a k n s‖ ≤ ∑' n, ‖a k n‖ := by
        have hsum_kn : Summable (fun n => ‖spectralTerm eigenvalue a k n s‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun n => spectralTerm_norm_le_of_re_pos eigenvalue a heig_pos k n s hs) (ha_sum k)
        exact le_trans (norm_tsum_le_tsum_norm hsum_kn)
          (hasSum_le (fun n => spectralTerm_norm_le_of_re_pos eigenvalue a heig_pos k n s hs)
            hsum_kn.hasSum (ha_sum k).hasSum)
      calc ‖(Complex.exp (-(left k : ℂ) * s) - Complex.exp (-(right k : ℂ) * s)) *
              (∑' n, spectralTerm eigenvalue a k n s)‖
          = ‖Complex.exp (-(left k : ℂ) * s) - Complex.exp (-(right k : ℂ) * s)‖ *
              ‖∑' n, spectralTerm eigenvalue a k n s‖ := norm_mul _ _
        _ ≤ 2 * (∑' n, ‖a k n‖) :=
            mul_le_mul hdiff_norm hinner_norm (norm_nonneg _) (by norm_num)
  exact hdiffH.analyticOnNhd hH_open

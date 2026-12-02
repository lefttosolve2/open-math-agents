import OMAStatements.S_mo_257538
import Mathlib

namespace OMA.S_mo_257538

open Set Filter PowerCurve PowerSeriesEdge
open scoped ContDiff Topology

private lemma lsc_tsum (f : ℕ → Icc (0 : ℝ) 1 → ℝ) (hcont : ∀ k, Continuous (f k))
    (hnn : ∀ k x, 0 ≤ f k x) (hsum : ∀ x, Summable fun k => f k x) :
    LowerSemicontinuous (fun x => ∑' k, f k x) := by
  intro x y hy
  have htend : Tendsto (fun n => ∑ k ∈ Finset.range n, f k x) atTop (𝓝 (∑' k, f k x)) :=
    (hsum x).hasSum.tendsto_sum_nat
  have hev : ∀ᶠ n in atTop, y < ∑ k ∈ Finset.range n, f k x :=
    htend.eventually (Ioi_mem_nhds hy)
  obtain ⟨N, hN⟩ := hev.exists
  have hcontN : Continuous (fun z => ∑ k ∈ Finset.range N, f k z) :=
    continuous_finsetSum _ fun k _ => hcont k
  have hnhds : {z | y < ∑ k ∈ Finset.range N, f k z} ∈ 𝓝 x :=
    hcontN.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hN)
  filter_upwards [hnhds] with z hz
  exact lt_of_lt_of_le hz (Summable.sum_le_tsum (Finset.range N) (fun k _ => hnn k z) (hsum z))

private lemma eta_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) : eta t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma eta_eq_one_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : eta t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma eta_mem_Icc (t : ℝ) : eta t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma value_of_abs_lt_one (x y : ℝ) (hy : |y| < 1) :
    value x y = x * y / (1 - y) := by
  unfold value term
  have hterm : (fun k : ℕ => x * y ^ (k + 1)) = (fun k : ℕ => (x * y) * y ^ k) := by
    ext k; rw [pow_succ']; ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_abs_lt_one hy]
  ring

private lemma mem_absDomain_of_abs_lt_one {x y : ℝ} (hy : |y| < 1) :
    (x, y) ∈ absDomain := by
  show Summable fun k => |x * y ^ (k + 1)|
  have heq : (fun k : ℕ => |x * y ^ (k + 1)|) = (fun k : ℕ => |x * y| * |y| ^ k) := by
    ext k; rw [pow_succ', ← mul_assoc, abs_mul, abs_pow]
  rw [heq]
  exact (summable_geometric_of_lt_one (abs_nonneg y) hy).mul_left |x * y|

private theorem w_main :
    (∀ (f : ℕ → (Icc (0:ℝ) 1) → ℝ), (∀ k, Continuous (f k)) →
      (∀ k x, 0 ≤ f k x) → (∀ x, Summable fun k => f k x) →
      LowerSemicontinuous (fun x => ∑' k, f k x)) ∧
    ContDiff ℝ ∞ gamma ∧ Topology.IsEmbedding gamma ∧ (∀ t, deriv gamma t ≠ 0) ∧
    gamma 0 = (1,0) ∧ gamma 1 = (0,1) ∧
    (∀ t ∈ Ioo (0:ℝ) 1, (gamma t).1 ∈ Ico 0 1 ∧ (gamma t).2 ∈ Ico 0 1) ∧
    (∀ t ∈ Icc (0:ℝ) 1, gamma t ∈ absDomain ∧ 0 ≤ along t ∧ along t < 1) ∧
    (∀ t ∈ Ico (0:ℝ) 1, gamma t ∈ interior absDomain) ∧ gamma 1 ∉ interior absDomain ∧
    (∀ t ∈ Icc (0:ℝ) (1/4), along t = 0) ∧
    (∀ t ∈ Ico (1/2:ℝ) 1, along t = t) ∧ along 1 = 0 ∧
    Tendsto along (𝓝[<] 1) (𝓝 1) ∧ ¬ContinuousWithinAt along (Icc 0 1) 1 := by
  have hcont_eta : ContDiff ℝ ∞ eta :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hcont_gamma : ContDiff ℝ ∞ gamma :=
    (contDiff_const.sub contDiff_id).prodMk (contDiff_id.mul hcont_eta)
  have hemb_gamma : Topology.IsEmbedding gamma := by
    have hleft : Function.LeftInverse (fun p : ℝ × ℝ => 1 - p.1) gamma := fun t => by
      simp [gamma]
    exact hleft.isEmbedding (continuous_const.sub continuous_fst) hcont_gamma.continuous
  have hderiv_ne : ∀ t, deriv gamma t ≠ 0 := by
    intro t h0
    have hdiff2 : DifferentiableAt ℝ (fun s => s * eta s) t :=
      ((contDiff_id.mul hcont_eta).differentiable (by simp)).differentiableAt
    have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hg : HasDerivAt gamma (-1, deriv (fun s => s * eta s) t) t :=
      h1.prodMk hdiff2.hasDerivAt
    have heq := hg.deriv
    rw [h0] at heq
    have hfst := congrArg Prod.fst heq
    norm_num at hfst
  have hgamma0 : gamma 0 = (1, 0) := by
    simp [gamma, eta_eq_zero_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hgamma1 : gamma 1 = (0, 1) := by
    simp [gamma, eta_eq_one_of_ge (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have hIoo : ∀ t ∈ Ioo (0 : ℝ) 1, (gamma t).1 ∈ Ico 0 1 ∧ (gamma t).2 ∈ Ico 0 1 := by
    rintro t ⟨ht0, ht1⟩
    have ⟨he0, he1⟩ := eta_mem_Icc t
    refine ⟨⟨by simp [gamma]; linarith, by simp [gamma]; linarith⟩,
      ⟨by simp [gamma]; exact mul_nonneg ht0.le he0, ?_⟩⟩
    simp only [gamma]
    nlinarith
  have hIco_y : ∀ t ∈ Ico (0 : ℝ) 1, |(gamma t).2| < 1 := by
    rintro t ⟨ht0, ht1⟩
    have ⟨he0, he1⟩ := eta_mem_Icc t
    have hnn : 0 ≤ (gamma t).2 := by simp [gamma]; exact mul_nonneg ht0 he0
    rw [abs_of_nonneg hnn]
    simp only [gamma]
    nlinarith
  have halong1 : along 1 = 0 := by
    simp [along, hgamma1, value, term]
  have hIcc : ∀ t ∈ Icc (0 : ℝ) 1, gamma t ∈ absDomain ∧ 0 ≤ along t ∧ along t < 1 := by
    rintro t ⟨ht0, ht1⟩
    rcases eq_or_lt_of_le ht1 with rfl | htlt
    · refine ⟨?_, by rw [halong1], by rw [halong1]; norm_num⟩
      show Summable fun k => |(gamma 1).1 * (gamma 1).2 ^ (k + 1)|
      simp [hgamma1]
    · have hy : |(gamma t).2| < 1 := hIco_y t ⟨ht0, htlt⟩
      have ⟨he0, he1⟩ := eta_mem_Icc t
      have hdom : gamma t ∈ absDomain := mem_absDomain_of_abs_lt_one hy
      have hval : along t = (1 - t) * (t * eta t) / (1 - t * eta t) := by
        simpa [along, gamma] using value_of_abs_lt_one (gamma t).1 (gamma t).2 hy
      have hden_pos : 0 < 1 - t * eta t := by nlinarith
      refine ⟨hdom, ?_, ?_⟩
      · rw [hval]
        exact div_nonneg (mul_nonneg (by linarith) (mul_nonneg ht0 he0)) hden_pos.le
      · rw [hval, div_lt_one hden_pos]
        nlinarith
  have hint_Ico : ∀ t ∈ Ico (0 : ℝ) 1, gamma t ∈ interior absDomain := by
    intro t ht
    have hopen : IsOpen {p : ℝ × ℝ | |p.2| < 1} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    have hsub : {p : ℝ × ℝ | |p.2| < 1} ⊆ absDomain := fun p hp =>
      mem_absDomain_of_abs_lt_one hp
    exact interior_maximal hsub hopen (hIco_y t ht)
  have hnot_int : gamma 1 ∉ interior absDomain := by
    intro hmem
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hmem
    obtain ⟨ε, hε, hball⟩ := hmem
    have hp : (ε / 2, (1 : ℝ)) ∈ Metric.ball (gamma 1) ε := by
      rw [Metric.mem_ball, hgamma1, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by simpa using hε⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hsum : Summable (fun k : ℕ => |(ε / 2) * (1 : ℝ) ^ (k + 1)|) := by
      simpa [absDomain, term] using hball hp
    have htend := hsum.tendsto_atTop_zero
    simp only [one_pow, mul_one, abs_of_pos (half_pos hε)] at htend
    have h0 : ε / 2 = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    linarith
  have hzero_Icc : ∀ t ∈ Icc (0 : ℝ) (1 / 4), along t = 0 := by
    rintro t ⟨_, ht⟩
    simp [along, gamma, eta_eq_zero_of_le ht, value, term]
  have hid_Ico : ∀ t ∈ Ico (1 / 2 : ℝ) 1, along t = t := by
    rintro t ⟨ht1, ht2⟩
    have hy : |(gamma t).2| < 1 := hIco_y t ⟨by linarith, ht2⟩
    rw [along, value_of_abs_lt_one (gamma t).1 (gamma t).2 hy]
    simp only [gamma, eta_eq_one_of_ge ht1, mul_one]
    have hne : (1 : ℝ) - t ≠ 0 := by linarith
    field_simp [hne]
  have htend1 : Tendsto along (𝓝[<] 1) (𝓝 1) := by
    have hev : along =ᶠ[𝓝[<] 1] id := by
      have hmem : Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
      filter_upwards [hmem] with t ht
      exact hid_Ico t ⟨ht.1.le, ht.2⟩
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).congr' hev.symm
  have hnot_cont : ¬ ContinuousWithinAt along (Icc 0 1) 1 := by
    intro hcont
    have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 1 :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one)
        fun t ht => ⟨ht.1.le, ht.2.le⟩)
    have hlt : Tendsto along (𝓝[<] 1) (𝓝 (along 1)) := hcont.tendsto.mono_left hle
    have heq := tendsto_nhds_unique htend1 hlt
    rw [halong1] at heq
    norm_num at heq
  exact ⟨lsc_tsum, hcont_gamma, hemb_gamma, hderiv_ne, hgamma0, hgamma1, hIoo, hIcc,
    hint_Ico, hnot_int, hzero_Icc, hid_Ico, halong1, htend1, hnot_cont⟩

end OMA.S_mo_257538

theorem OMA.solution : type_of% @OMA.S_mo_257538.main := OMA.S_mo_257538.w_main

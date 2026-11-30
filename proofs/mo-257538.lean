import OMAStatements.S_mo_257538
import Mathlib

open OMA.S_mo_257538 OMA.S_mo_257538.PowerCurve OMA.S_mo_257538.PowerSeriesEdge Set Filter
open scoped Topology ContDiff

lemma OMA.hasSum_term (x y : ℝ) (h : |y| < 1) : HasSum (term x y) (x*y/(1-y)) := by
  have := (hasSum_geometric_of_abs_lt_one h).mul_left (x*y)
  rw [div_eq_mul_inv]
  refine this.congr_fun fun k => ?_
  simp only [term]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_257538.main := by
  have e0 : ∀ t : ℝ, t ≤ 1/4 → eta t = 0 := fun t h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have e1 : ∀ t : ℝ, 1/2 ≤ t → eta t = 1 := fun t h =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hg : ContDiff ℝ ∞ gamma := by
    show ContDiff ℝ ∞ (fun t : ℝ => (1-t, t * Real.smoothTransition (4*t-1)))
    exact (contDiff_const.sub contDiff_id).prodMk (contDiff_id.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have g1 : gamma 1 = (0,1) := by simp [gamma, e1 1 (by norm_num)]
  have hy : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (gamma t).2 ∧ (gamma t).2 ≤ t := fun t ht =>
    ⟨mul_nonneg ht.1 (Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right ht.1 (Real.smoothTransition.le_one _)⟩
  have hlt : ∀ t ∈ Ico (0:ℝ) 1, |(gamma t).2| < 1 := by
    intro t ht
    have h := hy t ⟨ht.1, ht.2.le⟩
    rw [abs_of_nonneg h.1]
    exact lt_of_le_of_lt h.2 ht.2
  have h10 : along 1 = 0 := by simp [along, value, term, g1]
  have h11 : ∀ t ∈ Ico (1/2:ℝ) 1, along t = t := by
    intro t ht
    have a := hlt t ⟨by linarith [ht.1], ht.2⟩
    have s : along t = (gamma t).1 * (gamma t).2 / (1 - (gamma t).2) :=
      (OMA.hasSum_term _ _ a).tsum_eq
    have h2 : (gamma t).2 = t := by simp [gamma, e1 t ht.1]
    rw [s, h2]
    exact mul_div_cancel_left₀ t (sub_ne_zero.2 ht.2.ne')
  have hlim : Tendsto along (𝓝[<] 1) (𝓝 1) := by
    have : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (1/2:ℝ) < 1 by norm_num))] with t h1 h2
    exact (h11 t ⟨le_of_lt h2, h1⟩).symm
  refine ⟨?_, hg, ?_, ?_, by simp [gamma], g1, ?_, ?_, ?_, ?_, ?_, h11, h10, hlim, ?_⟩
  · intro f hc h0 hs x y hy
    have h2 : Tendsto (fun n => ∑ k ∈ Finset.range n, f k x) atTop (𝓝 (∑' k, f k x)) :=
      (hs x).hasSum.tendsto_sum_nat
    obtain ⟨n, hn⟩ := (h2.eventually (lt_mem_nhds hy)).exists
    have hc' : Continuous fun z => ∑ k ∈ Finset.range n, f k z :=
      continuous_finset_sum _ fun k _ => hc k
    filter_upwards [hc'.continuousAt.eventually (lt_mem_nhds hn)] with z hz
    exact hz.trans_le ((hs z).sum_le_tsum _ fun k _ => h0 k z)
  · exact Topology.IsEmbedding.of_comp hg.continuous continuous_fst
      (Homeomorph.subLeft (1:ℝ)).isEmbedding
  · intro t h
    have hd : HasDerivAt gamma (deriv gamma t) t := ((hg.differentiable (by simp)) t).hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (deriv gamma t).1 t :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := gamma t)).comp_hasDerivAt t hd
    have := h1.unique ((hasDerivAt_id t).const_sub 1)
    rw [h] at this
    norm_num at this
  · intro t ht
    have h := hy t ⟨ht.1.le, ht.2.le⟩
    exact ⟨⟨sub_nonneg.2 ht.2.le, sub_lt_self _ ht.1⟩, h.1, lt_of_le_of_lt h.2 ht.2⟩
  · intro t ht
    rcases ht.2.lt_or_eq with h | rfl
    · have a := hlt t ⟨ht.1, h⟩
      have s := OMA.hasSum_term (gamma t).1 (gamma t).2 a
      have s' : along t = (gamma t).1 * (gamma t).2 / (1 - (gamma t).2) := s.tsum_eq
      have hx : 0 ≤ (gamma t).1 := sub_nonneg.2 h.le
      have b := hy t ht
      have c : 0 < 1 - (gamma t).2 := by linarith [b.2]
      refine ⟨s.summable.abs, ?_, ?_⟩
      · rw [s']
        exact div_nonneg (mul_nonneg hx b.1) c.le
      · rw [s', div_lt_one c]
        show (1-t) * (gamma t).2 < 1 - (gamma t).2
        nlinarith [mul_le_mul_of_nonneg_right b.2 (show 0 ≤ 2 - t by linarith),
          mul_pos (sub_pos.2 h) (sub_pos.2 h)]
    · refine ⟨?_, by rw [h10], by rw [h10]; norm_num⟩
      simp [absDomain, term, g1]
  · intro t ht
    have hopen : IsOpen {z : ℝ × ℝ | |z.2| < 1} := isOpen_lt continuous_snd.abs continuous_const
    have hsub : {z : ℝ × ℝ | |z.2| < 1} ⊆ absDomain := fun z hz =>
      (OMA.hasSum_term z.1 z.2 hz).summable.abs
    exact interior_maximal hsub hopen (hlt t ht)
  · intro h
    rw [g1, mem_interior_iff_mem_nhds] at h
    have hc : Continuous fun x : ℝ => (x, (1:ℝ)) := continuous_id.prodMk continuous_const
    have h' : ∀ᶠ x in 𝓝 (0:ℝ), (x, (1:ℝ)) ∈ absDomain := hc.continuousAt.preimage_mem_nhds h
    obtain ⟨x, hx, hx0⟩ := ((h'.filter_mono (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))).and
      self_mem_nhdsWithin).exists
    have hx' : Summable fun k => |term x 1 k| := hx
    have this : Summable fun _ : ℕ => |x| := hx'.congr fun k => by simp [term]
    have e : |x| = 0 := tendsto_nhds_unique tendsto_const_nhds this.tendsto_atTop_zero
    exact hx0 (abs_eq_zero.1 e)
  · intro t ht
    simp [along, value, term, gamma, e0 t ht.2]
  · intro h
    have hle : 𝓝[<] (1:ℝ) ≤ 𝓝[Icc 0 1] 1 := by
      refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t h1 h2
      exact ⟨le_of_lt h2, le_of_lt h1⟩
    have := tendsto_nhds_unique (h.mono_left hle) hlim
    rw [h10] at this
    norm_num at this

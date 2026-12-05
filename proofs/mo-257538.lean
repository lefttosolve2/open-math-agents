import OMAStatements.S_mo_257538
import Mathlib

open Set Filter Topology
open scoped ContDiff
open OMA.S_mo_257538 OMA.S_mo_257538.PowerCurve OMA.S_mo_257538.PowerSeriesEdge

namespace OMAaux

-- A pointwise summable series of nonnegative continuous functions is lower semicontinuous.
lemma lsc_tsum {X : Type*} [TopologicalSpace X] (f : ℕ → X → ℝ) (hc : ∀ k, Continuous (f k))
    (hn : ∀ k x, 0 ≤ f k x) (hs : ∀ x, Summable fun k => f k x) :
    LowerSemicontinuous (fun x => ∑' k, f k x) := by
  intro x y hy
  have ht := (hs x).hasSum.tendsto_sum_nat
  obtain ⟨n, hn'⟩ := (ht.eventually (lt_mem_nhds hy)).exists
  have hcont : Continuous (fun x' => ∑ k ∈ Finset.range n, f k x') :=
    continuous_finset_sum _ (fun k _ => hc k)
  have hev : ∀ᶠ x' in 𝓝 x, y < ∑ k ∈ Finset.range n, f k x' :=
    hcont.continuousAt.eventually (lt_mem_nhds hn')
  filter_upwards [hev] with x' hx'
  exact hx'.trans_le ((hs x').sum_le_tsum (Finset.range n) (fun k _ => hn k x'))

lemma eta_nonneg (t : ℝ) : 0 ≤ eta t := Real.smoothTransition.nonneg _

lemma eta_le_one (t : ℝ) : eta t ≤ 1 := Real.smoothTransition.le_one _

lemma eta_eq_zero {t : ℝ} (h : t ≤ 1 / 4) : eta t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma eta_eq_one {t : ℝ} (h : 1 / 2 ≤ t) : eta t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma snd_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ (gamma t).2 :=
  mul_nonneg h (eta_nonneg t)

lemma snd_le {t : ℝ} (h : 0 ≤ t) : (gamma t).2 ≤ t := by
  have := mul_le_mul_of_nonneg_left (eta_le_one t) h
  simpa [gamma] using this

lemma hasSum_term (x : ℝ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    HasSum (fun k => term x y k) (x * (y / (1 - y))) := by
  have h := (hasSum_geometric_of_lt_one hy0 hy1).mul_left (x * y)
  have e : (fun k => term x y k) = fun k => x * y * y ^ k := by
    funext k
    unfold term
    ring
  rw [e]
  have e2 : x * (y / (1 - y)) = x * y * (1 - y)⁻¹ := by
    rw [div_eq_mul_inv]; ring
  rw [e2]
  exact h

lemma mem_absDomain_of_abs_lt {z : ℝ × ℝ} (h : |z.2| < 1) : z ∈ absDomain := by
  show Summable (fun k => |term z.1 z.2 k|)
  have h1 : Summable (fun k : ℕ => |z.1| * |z.2| * |z.2| ^ k) :=
    (summable_geometric_of_lt_one (abs_nonneg _) h).mul_left _
  refine h1.congr ?_
  intro k
  unfold term
  rw [abs_mul, abs_pow, pow_succ]
  ring

lemma gamma_contDiff : ContDiff ℝ ∞ gamma := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (4 * t - 1)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact (contDiff_const.sub contDiff_id).prodMk (contDiff_id.mul h)

lemma gamma_isEmbedding : Topology.IsEmbedding gamma := by
  refine Topology.IsEmbedding.of_leftInverse (f := fun z : ℝ × ℝ => 1 - z.1) ?_ ?_
    gamma_contDiff.continuous
  · intro t
    simp [gamma]
  · fun_prop

lemma gamma_deriv_ne (t : ℝ) : deriv gamma t ≠ 0 := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have hd : DifferentiableAt ℝ (fun s : ℝ => (gamma s).2) t :=
    (contDiff_snd.comp gamma_contDiff).differentiable (by simp) t
  have h := h1.prodMk hd.hasDerivAt
  have e : gamma = fun s : ℝ => (1 - s, (gamma s).2) := rfl
  rw [e, h.deriv]
  intro h0
  have := congrArg Prod.fst h0
  simp at this

lemma gamma_zero : gamma 0 = (1, 0) := by
  simp [gamma]

lemma gamma_one : gamma 1 = (0, 1) := by
  have : eta 1 = 1 := eta_eq_one (by norm_num)
  simp [gamma, this]

lemma along_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    along t = (1 - t) * ((gamma t).2 / (1 - (gamma t).2)) :=
  (hasSum_term (1 - t) (snd_nonneg h0) ((snd_le h0).trans_lt h1)).tsum_eq

lemma along_one : along 1 = 0 := by
  unfold along value
  rw [gamma_one]
  simp [term]

lemma not_mem_absDomain {x : ℝ} (hx : x ≠ 0) : (x, (1 : ℝ)) ∉ absDomain := by
  intro h
  have h' : Summable (fun _ : ℕ => |x|) := by
    have h2 : Summable (fun k => |term x 1 k|) := h
    simpa [term] using h2
  rw [summable_const_iff] at h'
  exact hx (abs_eq_zero.mp h')

lemma along_eq_self {t : ℝ} (ht : t ∈ Ico (1 / 2 : ℝ) 1) : along t = t := by
  have h0 : (0 : ℝ) ≤ t := by linarith [ht.1]
  rw [along_eq h0 ht.2]
  have e : (gamma t).2 = t := by simp [gamma, eta_eq_one ht.1]
  rw [e]
  have : (1 - t) ≠ 0 := by linarith [ht.2]
  field_simp

lemma along_tendsto : Tendsto along (𝓝[<] 1) (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine h.congr' ?_
  filter_upwards [Ico_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
  exact (along_eq_self ht).symm

end OMAaux

theorem OMA.solution : type_of% @OMA.S_mo_257538.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hc hn hs
    exact OMAaux.lsc_tsum f hc hn hs
  · exact OMAaux.gamma_contDiff
  · exact OMAaux.gamma_isEmbedding
  · exact OMAaux.gamma_deriv_ne
  · exact OMAaux.gamma_zero
  · exact OMAaux.gamma_one
  · intro t ht
    have h0 : (0 : ℝ) ≤ t := ht.1.le
    refine ⟨⟨?_, ?_⟩, OMAaux.snd_nonneg h0, (OMAaux.snd_le h0).trans_lt ht.2⟩
    · show (0 : ℝ) ≤ 1 - t
      linarith [ht.2]
    · show 1 - t < 1
      linarith [ht.1]
  · intro t ht
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1]
      refine ⟨?_, OMAaux.along_one.ge, ?_⟩
      · rw [OMAaux.gamma_one]
        show Summable (fun k => |term 0 1 k|)
        simp [term]
      · rw [OMAaux.along_one]
        exact zero_lt_one
    · have hy0 := OMAaux.snd_nonneg ht.1
      have hy1 := OMAaux.snd_le ht.1
      refine ⟨OMAaux.mem_absDomain_of_abs_lt ?_, ?_, ?_⟩
      · rw [abs_of_nonneg hy0]
        linarith
      · rw [OMAaux.along_eq ht.1 h1]
        exact mul_nonneg (by linarith) (div_nonneg hy0 (by linarith))
      · rw [OMAaux.along_eq ht.1 h1]
        have hpos : 0 < 1 - (gamma t).2 := by linarith
        have hle : (1 - t) * ((gamma t).2 / (1 - (gamma t).2)) ≤ t := by
          rw [← mul_div_assoc, div_le_iff₀ hpos]
          nlinarith
        linarith
  · intro t ht
    have hy0 := OMAaux.snd_nonneg ht.1
    have hy1 := OMAaux.snd_le ht.1
    have hopen : IsOpen {z : ℝ × ℝ | |z.2| < 1} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    refine interior_maximal (fun z hz => OMAaux.mem_absDomain_of_abs_lt hz) hopen ?_
    show |(gamma t).2| < 1
    rw [abs_of_nonneg hy0]
    linarith [ht.2]
  · rw [OMAaux.gamma_one]
    intro h
    have hn : absDomain ∈ 𝓝 ((0 : ℝ), (1 : ℝ)) := mem_interior_iff_mem_nhds.mp h
    have ht : Tendsto (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1), (1 : ℝ))) atTop
        (𝓝 ((0 : ℝ), (1 : ℝ))) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
    obtain ⟨n, hn'⟩ := (ht.eventually hn).exists
    exact OMAaux.not_mem_absDomain (by positivity) hn'
  · intro t ht
    have e : (gamma t).2 = 0 := by simp [gamma, OMAaux.eta_eq_zero ht.2]
    unfold along value
    rw [e]
    simp [term]
  · intro t ht
    exact OMAaux.along_eq_self ht
  · exact OMAaux.along_one
  · exact OMAaux.along_tendsto
  · intro hc
    have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] 1 :=
      nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)) Ioo_subset_Icc_self)
    have h1 : Tendsto along (𝓝[<] 1) (𝓝 (along 1)) := hc.mono_left hle
    have h2 := tendsto_nhds_unique h1 OMAaux.along_tendsto
    rw [OMAaux.along_one] at h2
    norm_num at h2

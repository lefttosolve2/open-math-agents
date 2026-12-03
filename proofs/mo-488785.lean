import OMAStatements.S_mo_488785
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace OMA.S_mo_488785

private noncomputable def kernel (z : ℝ) : ℝ :=
  Real.exp (-Real.exp z)

private theorem kernel_pos (z : ℝ) : 0 < kernel z :=
  Real.exp_pos _

private theorem kernel_le_one (z : ℝ) : kernel z ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos z).le)

private theorem kernel_antitone : Antitone kernel := by
  intro x y h
  exact Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr h))

private theorem kernel_continuous : Continuous kernel := by
  unfold kernel
  fun_prop

private theorem kernel_tendsto_atTop : Tendsto kernel atTop (𝓝 0) := by
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp Real.tendsto_exp_atTop

private theorem kernel_tendsto_atBot : Tendsto kernel atBot (𝓝 1) := by
  have h : Tendsto (fun z : ℝ => -Real.exp z) atBot (𝓝 0) := by
    simpa only [neg_zero] using Real.tendsto_exp_atBot.neg
  exact Real.tendsto_exp_nhds_zero_nhds_one.comp h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem integrable_bounded {f : Ω → ℝ} (hf : Measurable f)
    (h₀ : ∀ ω, 0 ≤ f ω) (h₁ : ∀ ω, f ω ≤ 1) : Integrable f μ := by
  refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable ?_
  exact ae_of_all _ fun ω => by simpa [Real.norm_of_nonneg (h₀ ω)] using h₁ ω

private theorem integral_le_measure_add {f : Ω → ℝ} {s : Set Ω} {c : ℝ}
    (hf : Integrable f μ) (hs : MeasurableSet s)
    (h₁ : ∀ ω, f ω ≤ 1) (hc : 0 ≤ c) (hout : ∀ ω ∉ s, f ω ≤ c) :
    (∫ ω, f ω ∂μ) ≤ μ.real s + c := by
  have hi : Integrable (s.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const _).indicator hs
  have h := integral_mono hf (hi.add (integrable_const c)) (fun ω => by
    change f ω ≤ s.indicator (fun _ : Ω => (1 : ℝ)) ω + c
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω]
      linarith [h₁ ω]
    · simpa [Set.indicator_of_notMem hω] using hout ω hω)
  simpa [integral_add hi (integrable_const c), integral_indicator_const (1 : ℝ) hs] using h

private theorem measure_mul_le_integral {f : Ω → ℝ} {s : Set Ω} {c : ℝ}
    (hf : Integrable f μ) (hs : MeasurableSet s)
    (h₀ : ∀ ω, 0 ≤ f ω) (hin : ∀ ω ∈ s, c ≤ f ω) :
    μ.real s * c ≤ ∫ ω, f ω ∂μ := by
  have h := integral_mono ((integrable_const c).indicator hs) hf (fun ω => by
    by_cases hω : ω ∈ s
    · simpa [Set.indicator_of_mem hω] using hin ω hω
    · simpa [Set.indicator_of_notMem hω] using h₀ ω)
  simpa [integral_indicator_const c hs, smul_eq_mul] using h

omit [IsProbabilityMeasure μ] in
private theorem integral_partition {m N : ℕ} {β : ℝ} {w : Fin m → ℝ}
    {E : Fin m → Ω → ℝ} (hE : ∀ i, Measurable (E i)) (hI : iIndepFun E μ)
    (hG : ∀ i, μ.map (E i) = gaussianReal 0 (N + 1 : ℝ≥0)) (t : ℝ) :
    (∫ ω, Real.exp (-t * partition β w E ω) ∂μ) = gaussianProduct N β w t := by
  let g (i : Fin m) (z : ℝ) := Real.exp (-t * (w i * Real.exp (-β * z)))
  have hg (i : Fin m) : Measurable (g i) := by
    unfold g
    fun_prop
  calc
    (∫ ω, Real.exp (-t * partition β w E ω) ∂μ) =
        ∫ ω, ∏ i, g i (E i ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      simp only [partition, g, Finset.mul_sum, Real.exp_sum]
    _ = ∏ i, ∫ ω, g i (E i ω) ∂μ :=
      hI.integral_fun_prod_comp (fun i => (hE i).aemeasurable)
        (fun i => (hg i).aestronglyMeasurable)
    _ = gaussianProduct N β w t := by
      unfold gaussianProduct
      apply Finset.prod_congr rfl
      intro i _
      change (∫ ω, g i (E i ω) ∂μ) =
        ∫ z, g i z ∂(gaussianReal 0 (N + 1 : ℝ≥0))
      rw [← hG i, integral_map (hE i).aemeasurable (hg i).aestronglyMeasurable]

private theorem threshold_criterion {f : ℕ → Ω → ℝ} {b : ℕ → ℝ} {L : ℝ}
    (hf : ∀ N, Measurable (f N)) (hb : ∀ N, 0 < b N) (hdiverge : Tendsto b atTop atTop) :
    TendstoInMeasure μ f atTop (fun _ => L) ↔
      (∀ x < L, Tendsto (fun N => ∫ ω, kernel (b N * (x - f N ω)) ∂μ) atTop (𝓝 1)) ∧
      (∀ x > L, Tendsto (fun N => ∫ ω, kernel (b N * (x - f N ω)) ∂μ) atTop (𝓝 0)) := by
  let K (N : ℕ) (x : ℝ) (ω : Ω) := kernel (b N * (x - f N ω))
  change TendstoInMeasure μ f atTop (fun _ => L) ↔
    (∀ x < L, Tendsto (fun N => ∫ ω, K N x ω ∂μ) atTop (𝓝 1)) ∧
    (∀ x > L, Tendsto (fun N => ∫ ω, K N x ω ∂μ) atTop (𝓝 0))
  have hK₀ N x ω : 0 ≤ K N x ω := (kernel_pos _).le
  have hK₁ N x ω : K N x ω ≤ 1 := kernel_le_one _
  have hK N x : Integrable (K N x) μ := by
    refine integrable_bounded ?_ (hK₀ N x) (hK₁ N x)
    have harg : Measurable (fun ω => b N * (x - f N ω)) :=
      measurable_const.mul (measurable_const.sub (hf N))
    exact kernel_continuous.measurable.comp harg
  have hD N x : Integrable (fun ω => 1 - K N x ω) μ :=
    (integrable_const 1).sub (hK N x)
  have hD₀ N x ω : 0 ≤ 1 - K N x ω := sub_nonneg.mpr (hK₁ N x ω)
  have hD₁ N x ω : 1 - K N x ω ≤ 1 := by linarith [hK₀ N x ω]
  have hD_eq N x :
      (∫ ω, 1 - K N x ω ∂μ) = 1 - ∫ ω, K N x ω ∂μ := by
    rw [integral_sub (integrable_const 1) (hK N x)]
    simp
  let bad (ε : ℝ) (N : ℕ) := {ω | ε ≤ |f N ω - L|}
  have hbad ε N : MeasurableSet (bad ε N) :=
    measurableSet_le measurable_const ((hf N).sub measurable_const).abs
  rw [tendstoInMeasure_iff_measureReal_norm]
  simp only [Real.norm_eq_abs]
  change (∀ ε > 0, Tendsto (fun N => μ.real (bad ε N)) atTop (𝓝 0)) ↔ _
  constructor
  · intro h
    constructor
    · intro x hx
      let ε := (L - x) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hkernel : Tendsto (fun N => kernel (b N * (-ε))) atTop (𝓝 1) :=
        kernel_tendsto_atBot.comp (hdiverge.atTop_mul_const_of_neg (neg_neg_of_pos hε))
      have hupper : Tendsto (fun N => μ.real (bad ε N) + (1 - kernel (b N * (-ε))))
          atTop (𝓝 0) := by
        simpa using (h ε hε).add ((tendsto_const_nhds (x := (1 : ℝ))).sub hkernel)
      have hzero : Tendsto (fun N => ∫ ω, 1 - K N x ω ∂μ) atTop (𝓝 0) := by
        refine squeeze_zero (fun N => integral_nonneg (hD₀ N x)) (fun N => ?_) hupper
        refine integral_le_measure_add (hD N x) (hbad ε N) (hD₁ N x)
          (sub_nonneg.mpr (kernel_le_one _)) (fun ω hω => ?_)
        have habs : |f N ω - L| < ε := lt_of_not_ge hω
        have harg : x - f N ω ≤ -ε := by
          have := (abs_lt.mp habs).1
          dsimp [ε] at *
          linarith
        exact sub_le_sub_left (kernel_antitone (mul_le_mul_of_nonneg_left harg (hb N).le)) _
      have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
      simpa [hD_eq] using hlim
    · intro x hx
      let ε := (x - L) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hkernel : Tendsto (fun N => kernel (b N * ε)) atTop (𝓝 0) :=
        kernel_tendsto_atTop.comp (hdiverge.atTop_mul_const hε)
      have hupper : Tendsto (fun N => μ.real (bad ε N) + kernel (b N * ε))
          atTop (𝓝 0) := by
        simpa using (h ε hε).add hkernel
      refine squeeze_zero (fun N => integral_nonneg (hK₀ N x)) (fun N => ?_) hupper
      refine integral_le_measure_add (hK N x) (hbad ε N) (hK₁ N x)
        (kernel_pos _).le (fun ω hω => ?_)
      have habs : |f N ω - L| < ε := lt_of_not_ge hω
      have harg : ε ≤ x - f N ω := by
        have := (abs_lt.mp habs).2
        dsimp [ε] at *
        linarith
      exact kernel_antitone (mul_le_mul_of_nonneg_left harg (hb N).le)
  · rintro ⟨hl, hr⟩ ε hε
    let lo := L - ε / 2
    let hi := L + ε / 2
    have hlo : lo < L := by dsimp [lo]; linarith
    have hhi : L < hi := by dsimp [hi]; linarith
    have hleft : Tendsto (fun N => ∫ ω, 1 - K N lo ω ∂μ) atTop (𝓝 0) := by
      simpa [hD_eq] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hl lo hlo)
    let c := min (1 - kernel 0) (kernel 0)
    have hc : 0 < c := by
      have hlt : kernel 0 < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos 0))
      exact lt_min (sub_pos.mpr hlt) (kernel_pos 0)
    let g (N : ℕ) (ω : Ω) := (1 - K N lo ω) + K N hi ω
    have hg N : Integrable (g N) μ := (hD N lo).add (hK N hi)
    have hg₀ N ω : 0 ≤ g N ω := add_nonneg (hD₀ N lo ω) (hK₀ N hi ω)
    have hbound N : μ.real (bad ε N) * c ≤ ∫ ω, g N ω ∂μ := by
      refine measure_mul_le_integral (hg N) (hbad ε N) (hg₀ N) (fun ω hω => ?_)
      change ε ≤ |f N ω - L| at hω
      rcases le_abs.mp hω with hω | hω
      · have harg : b N * (hi - f N ω) ≤ 0 := by
          apply mul_nonpos_of_nonneg_of_nonpos (hb N).le
          dsimp [hi]
          linarith
        have hk : kernel 0 ≤ K N hi ω := kernel_antitone harg
        exact (min_le_right _ _).trans (hk.trans (le_add_of_nonneg_left (hD₀ N lo ω)))
      · have harg : 0 ≤ b N * (lo - f N ω) := by
          apply mul_nonneg (hb N).le
          dsimp [lo]
          linarith
        have hk : K N lo ω ≤ kernel 0 := kernel_antitone harg
        exact (min_le_left _ _).trans ((sub_le_sub_left hk 1).trans
          (le_add_of_nonneg_right (hK₀ N hi ω)))
    have hg_lim : Tendsto (fun N => ∫ ω, g N ω ∂μ) atTop (𝓝 0) := by
      simpa [g, integral_add (hD _ _) (hK _ _)] using hleft.add (hr hi hhi)
    have hlim : Tendsto (fun N => (∫ ω, g N ω ∂μ) / c) atTop (𝓝 0) := by
      simpa using hg_lim.div_const c
    exact squeeze_zero (fun _ => measureReal_nonneg)
      (fun N => (le_div_iff₀ hc).2 (hbound N)) hlim

end OMA.S_mo_488785

open OMA.S_mo_488785

theorem OMA.solution : type_of% @OMA.S_mo_488785.main := by
  intro Ω _ μ _ n _ β w E hn _ _ hβ hw hE hI hG
  have htransform N (t : ℝ) :
      (∫ ω, Real.exp (-t * partition β (w N) (E N) ω) ∂μ) =
        gaussianProduct N β (w N) t :=
    integral_partition (hE N) (hI N) (hG N) t
  refine ⟨fun N t _ => htransform N t, ?_⟩
  intro a ha ha_diverge L
  let f (N : ℕ) (ω : Ω) := freeEnergy β (w N) (E N) ω / a N
  have hf N : Measurable (f N) := by
    unfold f freeEnergy partition
    have hmeas i : Measurable (E N i) := hE N i
    fun_prop
  have hpos N ω : 0 < partition β (w N) (E N) ω := by
    have : NeZero (n N) := ⟨Nat.ne_of_gt (hn N)⟩
    unfold partition
    exact Finset.sum_pos (fun i _ => mul_pos (hw N i) (Real.exp_pos _)) Finset.univ_nonempty
  have hK N (x : ℝ) :
      (∫ ω, kernel ((β * a N) * (x - f N ω)) ∂μ) =
        gaussianProduct N β (w N) (Real.exp (β * a N * x)) := by
    rw [← htransform]
    apply integral_congr_ae
    filter_upwards [] with ω
    have harg :
        (β * a N) * (x - f N ω) = β * a N * x + Real.log (partition β (w N) (E N) ω) := by
      dsimp [f, freeEnergy]
      field_simp [hβ.ne', (ha N).ne']
      ring
    rw [kernel, harg, Real.exp_add, Real.exp_log (hpos N ω), neg_mul]
  have hb_diverge : Tendsto (fun N => β * a N) atTop atTop := ha_diverge.const_mul_atTop hβ
  simpa only [hK] using
    (threshold_criterion (μ := μ) (L := L) hf (fun N => mul_pos hβ (ha N)) hb_diverge)

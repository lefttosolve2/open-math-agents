import OMAStatements.S_mo_326294
import Mathlib

/-!
# Proof for mo-326294: Smooth compactly supported approximation in mixed Lp

We prove the approximation theorem for any `f : Euclidean d → BallLp d R` in `MemLp f p volume`
with `1 < p < ∞`:
1. Given `ε > 0`, `MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le` provides a
   continuous, compactly supported function `h : Euclidean d → BallLp d R` within `ε / 2` of `f`
   in `eLpNorm`.
2. Convolving `h` with a normalized `ContDiffBump` function `φ.normed volume` of sufficiently
   small outer radius `δ ∈ (0, 1]` yields a compactly supported `C^2` function `g` whose
   support is contained in a fixed closed ball and whose pointwise error `‖g x - h x‖` is at
   most `η` by uniform continuity of `h`. Choosing `η` small makes `eLpNorm (g - h) p volume`
   at most `ε / 2`, hence `eLpNorm (g - f) p volume ≤ ε` by `eLpNorm_add_le`.
3. Every `iteratedFDeriv ℝ k g` (`k ≤ 2`) is continuous with compact support and hence bounded.
-/

namespace OMA.P_mo_326294

open MeasureTheory Filter
open scoped ENNReal Topology

private lemma bounded_iteratedFDeriv_of_hasCompactSupport_contDiff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} (hu_supp : HasCompactSupport u) (hu_diff : ContDiff ℝ 2 u)
    {k : ℕ} (hk : k ≤ 2) :
    ∃ C : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ k u x‖ ≤ C := by
  have hk_top : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  have hcont : Continuous (fun x => iteratedFDeriv ℝ k u x) :=
    hu_diff.continuous_iteratedFDeriv hk_top
  have hsupp : HasCompactSupport (iteratedFDeriv ℝ k u) := hu_supp.iteratedFDeriv k
  have hcompact : IsCompact ((fun x => ‖iteratedFDeriv ℝ k u x‖) '' tsupport (iteratedFDeriv ℝ k u)) :=
    hsupp.isCompact.image (continuous_norm.comp hcont)
  obtain ⟨C, hC⟩ := hcompact.bddAbove
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport (iteratedFDeriv ℝ k u)
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left C 0)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right C 0

private lemma exists_approx_single {d : ℕ} {E : Type*} {p : ℝ≥0∞}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (f : OMA.S_mo_326294.Euclidean d → E)
    (hf : MemLp f p volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : OMA.S_mo_326294.Euclidean d → E,
      HasCompactSupport g ∧ ContDiff ℝ 2 g ∧
      (∀ k ≤ 2, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ C) ∧
      eLpNorm (g - f) p volume ≤ ENNReal.ofReal ε := by
  have hε_half_ne : ENNReal.ofReal (ε / 2) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (half_pos hε)
  obtain ⟨h, hh_supp, hh_le, hh_cont, _⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le hp_top hε_half_ne
  obtain ⟨M₀, hM₀⟩ := hh_supp.isCompact.isBounded.subset_closedBall 0
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have htsupp_M : tsupport h ⊆ Metric.closedBall (0 : OMA.S_mo_326294.Euclidean d) M :=
    hM₀.trans (Metric.closedBall_subset_closedBall (le_max_left M₀ 0))
  let B : Set (OMA.S_mo_326294.Euclidean d) := Metric.closedBall 0 (M + 1)
  have hB_lt : volume B < ∞ := (isCompact_closedBall 0 (M + 1)).measure_lt_top
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  let V_meas : ℝ≥0∞ := volume B ^ (1 / p.toReal)
  have hV_lt : V_meas < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp_pos.le) hB_lt.ne
  let C_vol : ℝ := V_meas.toReal + 1
  have hC_pos : 0 < C_vol := by positivity
  let η : ℝ := ε / (2 * C_vol)
  have hη_pos : 0 < η := by positivity
  have hunif : UniformContinuous h := hh_supp.uniformContinuous_of_continuous hh_cont
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp hunif η hη_pos
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right δ₀ 1
  let φ : ContDiffBump (0 : OMA.S_mo_326294.Euclidean d) :=
    { rIn := δ / 2
      rOut := δ
      rIn_pos := half_pos hδ_pos
      rIn_lt_rOut := half_lt_self hδ_pos }
  let L : ℝ →L[ℝ] E →L[ℝ] E :=
    ContinuousLinearMap.lsmul ℝ ℝ
  let ψ : OMA.S_mo_326294.Euclidean d → ℝ := φ.normed volume
  let g : OMA.S_mo_326294.Euclidean d → E :=
    convolution ψ h L volume
  have hψ_supp : HasCompactSupport ψ := φ.hasCompactSupport_normed
  have hψ_diff : ContDiff ℝ (↑(2 : ℕ∞)) ψ := φ.contDiff_normed
  have hg_supp : HasCompactSupport g := hψ_supp.convolution L hh_supp
  have hg_diff : ContDiff ℝ 2 g :=
    hψ_supp.contDiff_convolution_left L hψ_diff hh_cont.locallyIntegrable
  have hg_deriv : ∀ k ≤ 2, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ C :=
    fun k hk => bounded_iteratedFDeriv_of_hasCompactSupport_contDiff hg_supp hg_diff hk
  have hψ_nonneg : ∀ y, 0 ≤ ψ y := by
    intro y
    change 0 ≤ φ.normed volume y
    rw [φ.normed_def y]
    refine div_nonneg (φ.nonneg' y) (integral_nonneg (fun z => φ.nonneg' z))
  have hψ_int : ∫ y, ψ y ∂volume = 1 := φ.integral_normed
  have hsupp_ball : Function.support ψ = Metric.ball 0 δ := φ.support_normed_eq
  have hgh_zero : ∀ x, x ∉ B → g x - h x = 0 := by
    intro x hx
    have hxM : M + 1 < dist x 0 := by
      simpa [B, Metric.mem_closedBall, not_le] using hx
    have hhx0 : h x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hx_ts
      have hx_le := Metric.mem_closedBall.mp (htsupp_M hx_ts)
      linarith
    have hgx0 : g x = 0 := by
      change convolution ψ h L volume x = 0
      rw [convolution_def]
      have hintegrand_zero :
          (fun y => (L (ψ y)) (h (x - y))) = fun _ => 0 := by
        funext y
        by_cases hy : y ∈ Metric.ball (0 : OMA.S_mo_326294.Euclidean d) δ
        · have hy1 : dist y 0 < 1 := (Metric.mem_ball.mp hy).trans_le hδ_le_one
          have hxy : h (x - y) = 0 := by
            apply image_eq_zero_of_notMem_tsupport
            intro hxy_ts
            have hxy_le : dist (x - y) 0 ≤ M := Metric.mem_closedBall.mp (htsupp_M hxy_ts)
            have htri : dist x 0 ≤ dist (x - y) 0 + dist y 0 := by
              simpa [dist_eq_norm, sub_add_cancel] using norm_add_le (x - y) y
            linarith
          simp [hxy]
        · have hψ0 : ψ y = 0 := by
            rw [← Function.notMem_support, hsupp_ball]
            exact hy
          simp [hψ0]
      rw [hintegrand_zero]
      simp
    simp [hgx0, hhx0]
  have hgh_bound : ∀ x, ‖g x - h x‖ ≤ η := by
    intro x
    have hψ_integrable : Integrable ψ volume :=
      hψ_diff.continuous.integrable_of_hasCompactSupport hψ_supp
    have hint1 : Integrable (fun y => ψ y • h (x - y)) volume := by
      refine (hψ_diff.continuous.smul (hh_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact ?_
      intro y hy
      by_contra hny
      have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hny
      exact hy (by simp [hψ0])
    have hint2 : Integrable (fun y => ψ y • h x) volume :=
      hψ_integrable.smul_const (h x)
    have hgx_eq : g x = ∫ y, ψ y • h (x - y) ∂volume := by
      change convolution ψ h L volume x = _
      rw [convolution_def]
      rfl
    have hhx_eq : h x = ∫ y, ψ y • h x ∂volume := by
      simp [integral_smul_const, hψ_int]
    have hdiff_eq : g x - h x = ∫ y, ψ y • (h (x - y) - h x) ∂volume := by
      conv_lhs => rw [hgx_eq, hhx_eq, ← integral_sub hint1 hint2]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
      dsimp only
      rw [smul_sub]
    rw [hdiff_eq]
    calc
      ‖∫ y, ψ y • (h (x - y) - h x) ∂volume‖
          ≤ ∫ y, ‖ψ y • (h (x - y) - h x)‖ ∂volume := norm_integral_le_integral_norm _
      _ = ∫ y, ψ y * ‖h (x - y) - h x‖ ∂volume := by
            refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
            dsimp only
            rw [norm_smul, Real.norm_of_nonneg (hψ_nonneg y)]
      _ ≤ ∫ y, ψ y * η ∂volume := by
            refine integral_mono ?_ (hψ_integrable.mul_const η) ?_
            · refine (hint1.sub hint2).norm.congr (Filter.Eventually.of_forall (fun y => ?_))
              dsimp only
              rw [Pi.sub_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (hψ_nonneg y)]
            · intro y
              by_cases hy : y ∈ Metric.ball (0 : OMA.S_mo_326294.Euclidean d) δ
              · have hxy_dist : dist (x - y) x < δ₀ := by
                  have hy_lt : ‖y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy
                  have hlt : dist (x - y) x < δ := by
                    simpa [dist_eq_norm, sub_sub_cancel_left, norm_neg] using hy_lt
                  exact hlt.trans_le (min_le_left δ₀ 1)
                have hle : ‖h (x - y) - h x‖ ≤ η := by
                  rw [← dist_eq_norm]
                  exact (hδ₀ hxy_dist).le
                exact mul_le_mul_of_nonneg_left hle (hψ_nonneg y)
              · have hψ0 : ψ y = 0 := by
                  rw [← Function.notMem_support, hsupp_ball]
                  exact hy
                simp [hψ0]
      _ = η := by
            rw [integral_mul_const, hψ_int, one_mul]
  have hmono : ∀ x, ‖(g - h) x‖ ≤ ‖B.indicator (fun _ => η) x‖ := by
    intro x
    by_cases hx : x ∈ B
    · simp only [Pi.sub_apply, Set.indicator_of_mem hx, Real.norm_of_nonneg hη_pos.le]
      exact hgh_bound x
    · simp only [Pi.sub_apply, Set.indicator_of_notMem hx, norm_zero]
      rw [hgh_zero x hx, norm_zero]
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hgh_lp : eLpNorm (g - h) p volume ≤ ENNReal.ofReal (ε / 2) := by
    calc
      eLpNorm (g - h) p volume
          ≤ eLpNorm (B.indicator (fun _ => η)) p volume := eLpNorm_mono hmono
      _ = ‖η‖ₑ * V_meas :=
            eLpNorm_indicator_const measurableSet_closedBall hp_ne_zero hp_top
      _ ≤ ENNReal.ofReal η * ENNReal.ofReal C_vol := by
            have hηe : ‖η‖ₑ = ENNReal.ofReal η := by
              rw [enorm_eq_nnnorm, Real.nnnorm_of_nonneg hη_pos.le, ENNReal.ofReal_eq_coe_nnreal hη_pos.le]
            have hV_le : V_meas ≤ ENNReal.ofReal C_vol := by
              rw [← ENNReal.ofReal_toReal hV_lt.ne]
              exact ENNReal.ofReal_le_ofReal (by linarith)
            rw [hηe]
            gcongr
      _ = ENNReal.ofReal (ε / 2) := by
            rw [← ENNReal.ofReal_mul hη_pos.le]
            congr 1
            dsimp [η]
            field_simp [hC_pos.ne']
  have hg_meas : AEStronglyMeasurable (g - h) volume :=
    (hg_diff.continuous.sub hh_cont).aestronglyMeasurable
  have hh_meas : AEStronglyMeasurable (h - f) volume :=
    hh_cont.aestronglyMeasurable.sub hf.aestronglyMeasurable
  have htri : eLpNorm (g - f) p volume ≤ ENNReal.ofReal ε := by
    have hsplit : g - f = (g - h) + (h - f) := by ext x; simp
    have hhf_le : eLpNorm (h - f) p volume ≤ ENNReal.ofReal (ε / 2) := by
      have hneg : h - f = -(f - h) := by ext x; simp
      rw [hneg, eLpNorm_neg]
      exact hh_le
    calc
      eLpNorm (g - f) p volume
          = eLpNorm ((g - h) + (h - f)) p volume := by rw [hsplit]
      _ ≤ eLpNorm (g - h) p volume + eLpNorm (h - f) p volume :=
            eLpNorm_add_le hg_meas hh_meas hp1.le
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hgh_lp hhf_le
      _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
            congr 1
            ring
  exact ⟨g, hg_supp, hg_diff, hg_deriv, htri⟩

end OMA.P_mo_326294

theorem OMA.solution : type_of% @OMA.S_mo_326294.main := by
  intro d R p f hp1 hp_top hf
  have hp_ne_top : p ≠ ⊤ := hp_top.ne
  have hex :
      ∀ n : ℕ, ∃ fn : OMA.S_mo_326294.Euclidean d → OMA.S_mo_326294.BallLp d R,
        HasCompactSupport fn ∧ ContDiff ℝ 2 fn ∧
        (∀ k ≤ 2, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k fn x‖ ≤ C) ∧
        MeasureTheory.eLpNorm (fn - f) p MeasureTheory.volume ≤
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    exact OMA.P_mo_326294.exists_approx_single hp1 hp_ne_top f hf (by positivity)
  choose g hg_supp hg_diff hg_deriv hg_le using hex
  refine ⟨g, fun n => ⟨hg_supp n, hg_diff n, hg_deriv n⟩, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => bot_le) hg_le
  have hreal : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using ENNReal.tendsto_ofReal hreal

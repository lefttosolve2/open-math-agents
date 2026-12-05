import OMAStatements.S_arxiv_2412_16883
import Mathlib

/-! The Gaussian likelihood is bounded by one. On an almost-everywhere convergent
subsequence this controls the normalizing constants, which then stay bounded
away from zero and supply a common bound for the Hellinger integrands. -/

open MeasureTheory Filter OMA.S_arxiv_2412_16883
open scoped Topology ENNReal

namespace GaussianSurrogate

private lemma likelihood_le {X d} (y : EuclideanSpace ℝ (Fin d))
    (G : X → EuclideanSpace ℝ (Fin d)) (x : X) : likelihood y G x ≤ 1 := by
  unfold likelihood
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y-G x‖])

private lemma likelihood_meas {X d} [MeasurableSpace X] (y : EuclideanSpace ℝ (Fin d))
    {G : X → EuclideanSpace ℝ (Fin d)} (hG : Measurable G) : Measurable (likelihood y G) := by
  unfold likelihood
  fun_prop

private lemma ae_convergence {X d} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (y : EuclideanSpace ℝ (Fin d)) (G : X → EuclideanSpace ℝ (Fin d))
    (F : ℕ → X → EuclideanSpace ℝ (Fin d)) (hm : Measurable G) (hmF : ∀ n, Measurable (F n))
    (conv : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    Tendsto (fun n => hellinger μ y G (F n)) atTop (𝓝 0) := by
  let L := likelihood y G
  let Ln (n : ℕ) := likelihood y (F n)
  let Z := evidence μ y G
  let Zn (n : ℕ) := evidence μ y (F n)
  have hL : Measurable L := likelihood_meas y hm
  have hLn (n) : Measurable (Ln n) := likelihood_meas y (hmF n)
  have hpos (x) : 0 < L x := Real.exp_pos _
  have hposn (n x) : 0 < Ln n x := Real.exp_pos _
  have hi : Integrable L μ := (integrable_const (1 : ℝ)).mono' hL.aestronglyMeasurable
    (.of_forall fun x => by simpa [Real.norm_eq_abs,abs_of_pos (hpos x)] using likelihood_le y G x)
  have hZ : 0 < Z := by
    unfold Z evidence
    exact integral_exp_pos hi
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun n => Ln n x) atTop (𝓝 (L x)) := by
    filter_upwards [conv] with x hx
    have c : Continuous (fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-(‖y-z‖^2)/2)) := by fun_prop
    exact (c.tendsto _).comp hx
  have hZn : Tendsto Zn atTop (𝓝 Z) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hLn n).aestronglyMeasurable) (integrable_const _) _ hLim
    exact fun n => .of_forall fun x => by
      simpa [Real.norm_eq_abs,abs_of_pos (hposn n x)] using likelihood_le y (F n) x
  let D (n : ℕ) (x : X) := (Real.sqrt (L x / Z) - Real.sqrt (Ln n x / Zn n))^2
  have hd : ∀ᵐ x ∂μ, Tendsto (fun n => D n x) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hLim] with x hx
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp (hx.div hZn hZ.ne')
    simpa [D] using ((tendsto_const_nhds (x := Real.sqrt (L x / Z))).sub hs).pow 2
  have lower := hZn.eventually (lt_mem_nhds (show Z/2 < Z by linarith))
  have bd : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖D n x‖ ≤ 3 / Z := by
    filter_upwards [lower] with n hn
    apply Eventually.of_forall
    intro x
    have hnpos : 0 < Zn n := by linarith
    have h1 : L x / Z ≤ 1 / Z := div_le_div_of_nonneg_right (likelihood_le y G x) hZ.le
    have h2 : Ln n x / Zn n ≤ 2 / Z := by
      calc _ ≤ 1 / Zn n := div_le_div_of_nonneg_right (likelihood_le y (F n) x) hnpos.le
           _ ≤ _ := (div_le_div_iff₀ hnpos hZ).mpr (by linarith)
    have ha := Real.sq_sqrt (div_nonneg (hpos x).le hZ.le)
    have hb := Real.sq_sqrt (div_nonneg (hposn n x).le hnpos.le)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ D n x from sq_nonneg _)]
    dsimp only [D]
    calc _ ≤ (Real.sqrt (L x / Z))^2 + (Real.sqrt (Ln n x / Zn n))^2 := by
           nlinarith only [mul_nonneg (Real.sqrt_nonneg (L x / Z)) (Real.sqrt_nonneg (Ln n x / Zn n))]
         _ = L x / Z + Ln n x / Zn n := by rw [ha,hb]
         _ ≤ 1 / Z + 2 / Z := add_le_add h1 h2
         _ = 3 / Z := by ring
  have integ := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := D)
    (f := fun _ => (0:ℝ)) (fun _ => 3/Z)
    (.of_forall fun n => (show Measurable (D n) by dsimp [D]; fun_prop).aestronglyMeasurable)
    bd (integrable_const _) hd
  have h0 : Tendsto (fun n => (∫ x, D n x ∂μ) / 2) atTop (𝓝 0) := by
    simpa using integ.div_const 2
  change Tendsto (fun n => Real.sqrt ((∫ x, D n x ∂μ) / 2)) atTop (𝓝 0)
  simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp h0

end GaussianSurrogate

open GaussianSurrogate in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16883.main := by
  intro X _ μ _ d y G F hG hF herr
  have small : Tendsto (fun ε => eLpNorm (F ε - G) 2 μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto ENNReal.ofReal (𝓝[>] (0:ℝ)) (𝓝 0) by
        simpa using ENNReal.tendsto_ofReal (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))) 
      (.of_forall fun _ => bot_le)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact herr ε hε
  have inMeasure := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (fun ε => (hF ε).aestronglyMeasurable) hG.aestronglyMeasurable small
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hn
  obtain ⟨ks,_,hk⟩ := (inMeasure.comp hn).exists_seq_tendsto_ae
  exact ⟨ks,ae_convergence μ y G (fun n => F (ns (ks n))) hG (fun _ => hF _) hk⟩

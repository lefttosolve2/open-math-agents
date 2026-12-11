import OMAStatements.S_mo_242039
import Mathlib

-- Problem: mo-242039
-- Upstream: https://mathoverflow.net/questions/242039
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_242039

open OMA.S_mo_242039
open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable def dens (z : ℝ × ℝ) : ℝ :=
  Real.exp (-(Real.exp (z.2 ^ 2) * z.1) ^ 2)

theorem dens_cont : Continuous dens := by
  unfold dens
  fun_prop

theorem dens_pos (z : ℝ × ℝ) : 0 < dens z := Real.exp_pos _

theorem dens_integrable : Integrable dens := by
  change Integrable dens ((volume : Measure ℝ).prod (volume : Measure ℝ))
  apply (integrable_prod_iff' dens_cont.aestronglyMeasurable).2
  constructor
  · filter_upwards [] with y
    simpa [dens] using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).comp_mul_left'
      (Real.exp_ne_zero (y ^ 2))
  · have heq (y : ℝ) :
        (∫ x : ℝ, ‖dens (x, y)‖) =
          Real.exp (-y ^ 2) * (∫ x : ℝ, Real.exp (-x ^ 2)) := by
      simp_rw [Real.norm_eq_abs, abs_of_pos (dens_pos _), dens]
      rw [Measure.integral_comp_mul_left (fun x : ℝ => Real.exp (-x ^ 2))]
      rw [abs_of_pos (inv_pos.mpr (Real.exp_pos _)), ← Real.exp_neg, smul_eq_mul]
    simp_rw [heq]
    exact (by simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1) :
      Integrable (fun y : ℝ => Real.exp (-y ^ 2))).mul_const _

noncomputable def mu : Measure (ℝ × ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal (dens z))

theorem mu_finite : mu univ < ∞ := by
  rw [mu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal dens_integrable (ae_of_all _ fun z => (dens_pos z).le)]
  exact ENNReal.ofReal_lt_top

theorem mu_pos : 0 < mu halfPlane := by
  apply pos_iff_ne_zero.mpr
  unfold mu
  intro hzero
  rw [withDensity_apply_eq_zero (dens_cont.measurable.ennreal_ofReal)] at hzero
  have heq : {z | ENNReal.ofReal (dens z) ≠ 0} = univ := by
    ext z
    simp [(dens_pos z)]
  rw [heq, univ_inter] at hzero
  have hsub : Icc (-1 : ℝ) 0 ×ˢ Icc (0 : ℝ) 1 ⊆ halfPlane := by
    intro z hz
    exact hz.1.2
  have hvol : (volume : Measure (ℝ × ℝ)) (Icc (-1 : ℝ) 0 ×ˢ Icc (0 : ℝ) 1) = 1 := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) _ = _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
  have hpos : 0 < (volume : Measure (ℝ × ℝ)) halfPlane :=
    (show (0 : ℝ≥0∞) < 1 by norm_num).trans_le (hvol ▸ measure_mono hsub)
  exact hpos.ne' hzero

theorem ball_closed (p : ℝ≥0∞) [Fact (1 ≤ p)] : IsClosed (lpBall p) :=
  Metric.isClosed_closedBall.preimage (WithLp.prod_continuous_toLp p ℝ ℝ)

theorem ball_convex (p : ℝ≥0∞) [Fact (1 ≤ p)] : Convex ℝ (lpBall p) := by
  exact (convex_closedBall (0 : WithLp p (ℝ × ℝ)) 1).linear_preimage
    (WithLp.linearEquiv p ℝ (ℝ × ℝ)).symm.toLinearMap

theorem strip_sub (p : ℝ≥0∞) [Fact (1 ≤ p)] {r : ℝ} {z : ℝ × ℝ}
    (hz : z.1 ≤ r) : z ∈ enlarged (lpBall p) r := by
  refine ⟨(z.1 - r, z.2), ?_, (1, 0), ?_, ?_⟩
  · exact sub_nonpos.mpr hz
  · change dist (WithLp.toLp p ((1 : ℝ), (0 : ℝ))) 0 ≤ 1
    rw [dist_zero_right, WithLp.norm_toLp_fst]
    norm_num
  · apply Prod.ext <;> simp [Prod.smul_mk, smul_eq_mul]

theorem dens_lower {r N : ℝ} (_hr : 0 < r) (hN : 0 ≤ N)
    (hsmall : r ≤ Real.exp (-N ^ 2)) {z : ℝ × ℝ}
    (hz : z ∈ Ioc (0 : ℝ) r ×ˢ Icc (0 : ℝ) N) : Real.exp (-1) ≤ dens z := by
  have hx : 0 < z.1 := hz.1.1
  have hxr : z.1 ≤ r := hz.1.2
  have hy : 0 ≤ z.2 := hz.2.1
  have hyN : z.2 ≤ N := hz.2.2
  have he : Real.exp (z.2 ^ 2) ≤ Real.exp (N ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmul : Real.exp (z.2 ^ 2) * z.1 ≤ 1 := calc
    _ ≤ Real.exp (N ^ 2) * r := by gcongr
    _ ≤ Real.exp (N ^ 2) * Real.exp (-N ^ 2) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; simp
  unfold dens
  apply Real.exp_le_exp.mpr
  have hn : 0 ≤ Real.exp (z.2 ^ 2) * z.1 := by positivity
  nlinarith

theorem quotient_lower (p : ℝ≥0∞) [Fact (1 ≤ p)] {r N : ℝ}
    (hr : 0 < r) (hN : 0 ≤ N) (hsmall : r ≤ Real.exp (-N ^ 2)) :
    Real.exp (-1) * N ≤ quotient mu (lpBall p) r := by
  let : IsFiniteMeasure mu := ⟨mu_finite⟩
  let t : Set (ℝ × ℝ) := Ioc (0 : ℝ) r ×ˢ Icc (0 : ℝ) N
  have ht : MeasurableSet t := measurableSet_Ioc.prod measurableSet_Icc
  have hvol : (volume : Measure (ℝ × ℝ)) t = ENNReal.ofReal r * ENNReal.ofReal N := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) _ = _
    rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc]
    simp
  have hlow : ENNReal.ofReal (Real.exp (-1)) * (volume : Measure (ℝ × ℝ)) t ≤ mu t := by
    rw [mu, withDensity_apply _ ht, ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem ht] with z hz
    exact ENNReal.ofReal_le_ofReal (dens_lower hr hN hsmall hz)
  have hlow' := ENNReal.toReal_mono (measure_ne_top mu t) hlow
  rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal hN] at hlow'
  have hd : Disjoint halfPlane t := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact (not_lt_of_ge hz) hz'.1.1
  have hsub : halfPlane ∪ t ⊆ enlarged (lpBall p) r := by
    intro z hz
    apply strip_sub p
    rcases hz with hz | hz
    · exact (show z.1 ≤ 0 from hz).trans hr.le
    · exact hz.1.2
  have hh := ENNReal.toReal_mono (measure_ne_top mu _) (measure_mono (μ := mu) hsub)
  rw [measure_union hd ht, ENNReal.toReal_add (measure_ne_top mu _) (measure_ne_top mu _)] at hh
  unfold quotient
  apply (le_div_iff₀ hr).mpr
  linarith [show Real.exp (-1) * N * r = Real.exp (-1) * (r * N) by ring]

theorem no_limit (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ ∃ L : ℝ, Tendsto (quotient mu (lpBall p)) (𝓝[>] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  let N : ℝ := (|L| + 1) / Real.exp (-1)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have heq : Real.exp (-1) * N = |L| + 1 := by
    dsimp [N]
    field_simp
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, Real.exp (-1) * N ≤ quotient mu (lpBall p) r := by
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < Real.exp (-N ^ 2) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (Real.exp_pos _))
    filter_upwards [eventually_mem_nhdsWithin, hsmall] with r hr hr'
    exact quotient_lower p hr hN hr'.le
  have := le_of_tendsto_of_tendsto tendsto_const_nhds hL hev
  rw [heq] at this
  linarith [le_abs_self L]

end OMA.Aux_mo_242039

open MeasureTheory Set OMA.S_mo_242039 OMA.Aux_mo_242039
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_242039.main := by
  refine ⟨?_, ?_, dens, dens_cont, fun z => (dens_pos z).le, ?_⟩
  · exact isClosed_le continuous_fst continuous_const
  · intro x hx y hy a b ha hb hab
    change a * x.1 + b * y.1 ≤ 0
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
      (mul_nonpos_of_nonneg_of_nonpos hb hy)
  · change mu univ < ∞ ∧ 0 < mu halfPlane ∧ _
    refine ⟨mu_finite, mu_pos, ?_⟩
    intro p hp
    let : Fact (1 ≤ p) := ⟨hp⟩
    exact ⟨ball_closed p, ball_convex p, no_limit p⟩

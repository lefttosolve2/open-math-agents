import OMAStatements.S_mo_288937

open MeasureTheory Set Filter Topology
namespace PositiveIntegral
noncomputable def G (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x*Real.exp ((1/4:ℝ)*(∫ t in (1:ℝ)..x, f t^2))
lemma G_pos {f : ℝ → ℝ} (hf : ∀ x, 0 < x → 0 < f x) (x : ℝ) (hx : 0 < x) : 0 < G f x :=
  mul_pos (hf x hx) (Real.exp_pos _)
lemma G_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) : ContinuousOn (G f) (Ioi 0) := by
  have hsq : ContinuousOn (fun t => f t^2) (Ioi 0) := hf.pow 2
  have hint (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (fun t => f t^2) volume a b :=
    (hsq.mono (by intro x hx;exact lt_of_lt_of_le (lt_min ha hb) hx.1)).intervalIntegrable
  have hprim : ContinuousOn (fun x => ∫ t in (1:ℝ)..x, f t^2) (Ioi 0) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    exact (intervalIntegral.integral_hasDerivAt_right (hint 1 x (by norm_num) hx)
      ⟨Ioi 0,Ioi_mem_nhds hx,hsq.aestronglyMeasurable measurableSet_Ioi⟩
      (hsq.continuousAt (Ioi_mem_nhds hx))).continuousAt
  exact hf.mul ((continuousOn_const.mul hprim).rexp)
lemma complex_integral (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, (f x:ℂ)*Complex.exp ((1/4:ℂ)*((∫ t in (1:ℝ)..x, f t^2 : ℝ):ℂ))) =
      ((∫ x in a..b, G f x : ℝ):ℂ) := by
  have he : (fun x => (f x:ℂ)*Complex.exp ((1/4:ℂ)*((∫ t in (1:ℝ)..x, f t^2 : ℝ):ℂ))) =
      (fun x => (G f x:ℂ)) := by
    funext x
    norm_num [G,Complex.ofReal_mul,Complex.ofReal_exp]
  rw [he,intervalIntegral.integral_ofReal]
theorem impossible (f : ℝ → ℝ) (hf : ∀ x, 0 < x → 0 < f x) (hfc : ContinuousOn f (Ioi 0))
    (z : ℂ)
    (hleft : Tendsto (fun e : ℝ => ∫ x in e..(1:ℝ),
      (f x:ℂ)*Complex.exp ((1/4:ℂ)*((∫ t in (1:ℝ)..x, f t^2 : ℝ):ℂ))) (𝓝[>] 0) (𝓝 z))
    (hright : Tendsto (fun R : ℝ => ∫ x in (1:ℝ)..R,
      (f x:ℂ)*Complex.exp ((1/4:ℂ)*((∫ t in (1:ℝ)..x, f t^2 : ℝ):ℂ))) atTop (𝓝 (-z))) : False := by
  have hL : Tendsto (fun e : ℝ => ∫ x in e..(1:ℝ), G f x) (𝓝[>] 0) (𝓝 z.re) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp hleft
    simpa only [Function.comp_def,complex_integral,Complex.ofReal_re] using h
  have hR : Tendsto (fun R : ℝ => ∫ x in (1:ℝ)..R, G f x) atTop (𝓝 (-z.re)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp hright
    simpa only [Function.comp_def,complex_integral,Complex.ofReal_re,Complex.neg_re] using h
  have he1 : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hnonneg : ∀ᶠ e : ℝ in 𝓝[>] 0, 0≤∫ x in e..(1:ℝ), G f x := by
    filter_upwards [self_mem_nhdsWithin,he1] with e he he1
    exact intervalIntegral.integral_nonneg he1.le (fun x hx => (G_pos hf x (lt_of_lt_of_le he hx.1)).le)
  have hz : 0≤z.re := ge_of_tendsto hL hnonneg
  have hgc := G_cont hfc
  have hc : 0 < ∫ x in (1:ℝ)..2, G f x := by
    apply intervalIntegral.integral_pos (by norm_num)
    · exact hgc.mono (fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
    · intro x hx
      exact (G_pos hf x (lt_trans (by norm_num) hx.1)).le
    · exact ⟨1,by norm_num,G_pos hf 1 (by norm_num)⟩
  have htail : ∀ᶠ R : ℝ in atTop, (∫ x in (1:ℝ)..2, G f x)≤∫ x in (1:ℝ)..R, G f x := by
    filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR2
    apply intervalIntegral.integral_mono_interval le_rfl (by norm_num) hR2
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
      exact (G_pos hf x (lt_trans (by norm_num) hx.1)).le
    · apply (hgc.mono ?_).intervalIntegrable
      intro x hx
      have hr : (0:ℝ) < R := by linarith
      exact lt_of_lt_of_le (lt_min (by norm_num) hr) hx.1
  have hneg := ge_of_tendsto hR htail
  linarith
end PositiveIntegral
namespace OMA.S_mo_288937

open Filter Topology

theorem whole :
    ¬ ∃ (f : ℝ → ℝ) (a : ℝ),
      0  <  a ∧
      (∀ x : ℝ, 0  <  x → 0  <  f x) ∧
      (∀ n : ℕ, ContDiffOn ℝ n f (Set.Ioi 0)) ∧
      Tendsto (fun x : ℝ => f x / x ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun x : ℝ => f x / x ^ (-(1 / 2 : ℝ) + a)) atTop (𝓝 1) ∧
      ∀ s : ℂ, 0  <  s.re → s.re  <  1 / 2 → ∃ z : ℂ,
        Tendsto (fun ε : ℝ => ∫ x in ε..(1 : ℝ),
          (f x : ℂ) * Complex.exp (s * ((∫ t in (1 : ℝ)..x, f t ^ 2 : ℝ) : ℂ)))
          (𝓝[>] 0) (𝓝 z) ∧
        Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R,
          (f x : ℂ) * Complex.exp (s * ((∫ t in (1 : ℝ)..x, f t ^ 2 : ℝ) : ℂ)))
          atTop (𝓝 (-z)) := by
  rintro ⟨f,a,ha,hf,hsm,hzero,hinfty,hall⟩
  obtain ⟨z,hL,hR⟩ := hall (1/4:ℂ) (by norm_num) (by norm_num)
  exact PositiveIntegral.impossible f hf (hsm 0).continuousOn z hL hR

end OMA.S_mo_288937


theorem OMA.solution : type_of% @OMA.S_mo_288937.main := OMA.S_mo_288937.whole

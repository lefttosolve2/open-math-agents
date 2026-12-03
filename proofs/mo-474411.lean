import OMAStatements.S_mo_474411

open MeasureTheory Set Filter Topology
namespace OMA.S_mo_474411

noncomputable def G (g : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, g s
lemma G_deriv {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) : HasDerivAt (G g) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
lemma G_cont {g : ℝ → ℝ} (hg : Continuous g) : Continuous (G g) :=
  continuous_iff_continuousAt.2 fun t => (G_deriv hg t).continuousAt

lemma forward {g x : ℝ → ℝ} (hg : Continuous g)
    (hx : Solves (fun t => t*g t) x) :
    ∃ b : ℝ, ∀ t ∈ Ioc 0 1, x t = t*g t + G g t + b := by
  obtain ⟨hxc, ⟨M,hM⟩, he⟩ := hx
  have hxi : IntegrableOn x (Ioc (0:ℝ) 1) := by
    apply IntegrableOn.of_bound (by simp) (hxc.aestronglyMeasurable measurableSet_Ioc) M
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    simpa only [Real.norm_eq_abs] using hM t ht
  have hint (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : IntervalIntegrable x volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
    exact hxi.mono_set (fun s hs => ⟨hs.1,hs.2.trans ht.2⟩)
  have hAc : ContinuousOn (G x) (Icc (0:ℝ) 1) := by
    change ContinuousOn (fun t => ∫ s in (0:ℝ)..t, x s) (Icc (0:ℝ) 1)
    simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using
      (intervalIntegral.continuousOn_primitive_interval' (hint 1 (by norm_num)) (left_mem_uIcc : (0:ℝ) ∈ uIcc 0 1))
  have hAd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt (G x) (x t) t := by
    have hxt : ContinuousAt x t := hxc.continuousAt (Ioc_mem_nhds ht.1 ht.2)
    exact intervalIntegral.integral_hasDerivAt_right (hint t ⟨ht.1.le,ht.2.le⟩)
      ⟨Ioc (0:ℝ) 1, Ioc_mem_nhds ht.1 ht.2, hxc.aestronglyMeasurable measurableSet_Ioc⟩ hxt
  let A : ℝ → ℝ := fun t => G x t / t
  have hAd' (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt A (g t) t := by
    have hd := (hAd t ht).div (hasDerivAt_id t) ht.1.ne'
    have hEq := he t ⟨ht.1,ht.2.le⟩
    change x t - G x t / t = t*g t at hEq
    apply hd.congr_deriv
    dsimp only [id_eq]
    field_simp [ht.1.ne'] at hEq ⊢
    nlinarith
  obtain ⟨b,hb⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq
    (convex_Ioo (0:ℝ) 1).isPreconnected
    (fun t ht => (hAd' t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (G_deriv hg t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hAd' t ht).deriv,(G_deriv hg t).deriv])
  have hAc' : ContinuousOn A (Ioc (0:ℝ) 1) :=
    (hAc.mono (fun t ht => ⟨ht.1.le,ht.2⟩)).div continuousOn_id (fun t ht => ht.1.ne')
  have hb' : (Ioc (0:ℝ) 1).EqOn A (fun t => G g t + b) := by
    apply hb.of_subset_closure hAc' ((G_cont hg).add continuous_const).continuousOn
      (fun t ht => ⟨ht.1,ht.2.le⟩)
    rw [closure_Ioo (show (0:ℝ) ≠ 1 by norm_num)]
    exact fun t ht => ⟨ht.1.le,ht.2⟩
  refine ⟨b,fun t ht => ?_⟩
  have h1 := he t ht
  have h2 := hb' ht
  change G x t / t = G g t + b at h2
  change x t - G x t / t = t*g t at h1
  linarith

lemma backward {g x : ℝ → ℝ} (hg : Continuous g)
    (hx : ∃ b : ℝ, ∀ t ∈ Ioc 0 1, x t = t*g t + G g t + b) :
    Solves (fun t => t*g t) x := by
  obtain ⟨b,hb⟩ := hx
  let z : ℝ → ℝ := fun t => t*g t + G g t + b
  have zc : Continuous z := (continuous_id.mul hg |>.add (G_cont hg)).add continuous_const
  have xc : ContinuousOn x (Ioc (0:ℝ) 1) := zc.continuousOn.congr (fun t ht => hb t ht)
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).bddAbove_image zc.abs.continuousOn
  refine ⟨xc,⟨M,fun t ht => ?_⟩,fun t ht => ?_⟩
  · rw [hb t ht]
    exact hM ⟨t,⟨ht.1.le,ht.2⟩,rfl⟩
  · have hEq : (∫ s in (0:ℝ)..t,x s) = ∫ s in (0:ℝ)..t,z s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with s hs
      rw [uIoc_of_le ht.1.le] at hs
      exact hb s ⟨hs.1,hs.2.trans ht.2⟩
    have hd (s : ℝ) : HasDerivAt (fun u : ℝ => u * (G g u + b)) (z s) s := by
      have h := (hasDerivAt_id s).mul ((G_deriv hg s).add_const b)
      apply h.congr_deriv
      dsimp [z]
      ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (zc.intervalIntegrable 0 t)
    rw [hEq,hb t ht,hi]
    simp only [zero_mul,sub_zero]
    field_simp [ht.1.ne']
    ring

theorem whole : ∀ (g x : ℝ → ℝ), Continuous g →
    (Solves (fun t => t * g t) x ↔
      ∃ b : ℝ, ∀ t ∈ Ioc 0 1, x t = t * g t + (∫ s in 0..t, g s) + b) := by
  intro g x hg
  exact ⟨forward hg,backward hg⟩
end OMA.S_mo_474411

theorem OMA.solution : type_of% @OMA.S_mo_474411.main := OMA.S_mo_474411.whole

import OMAStatements.S_mo_93897

open Filter Set MeasureTheory OMA.S_mo_93897
open scoped Pointwise symmDiff Topology

theorem OMA.solution : type_of% @OMA.S_mo_93897.main := by
  classical
  intro G _ _ _ μ _ S hS hfolner
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let a (f : G → ℝ) (n : ℕ) := (∫ x in S n, f x ∂μ) / μ.real (S n)
  have hm (n : ℕ) : 0 < μ.real (S n) :=
    ENNReal.toReal_pos (hS n).2.1.ne' (hS n).2.2.ne
  have integrable {f : G → ℝ} (hf : boundedMeasurable f) {T : Set G} (hT : μ T < ⊤) :
      IntegrableOn f T μ := by
    obtain ⟨hfm, C, hC⟩ := hf
    exact μ.integrableOn_of_bounded hT.ne hfm.aestronglyMeasurable (Eventually.of_forall hC)
  let m (f : G → ℝ) : ℝ := lim (Filter.map (a f) U)
  have hm_lim (f : G → ℝ) (hf : boundedMeasurable f) : Tendsto (a f) U (𝓝 (m f)) := by
    obtain ⟨C, hC⟩ := hf.2
    have hbound (n : ℕ) : a f n ∈ Icc (-C) C := by
      apply abs_le.mp
      rw [show |a f n| = ‖∫ x in S n, f x ∂μ‖ / μ.real (S n) by
        simp [a, abs_div, abs_of_pos (hm n), Real.norm_eq_abs]]
      apply (div_le_iff₀ (hm n)).2
      simpa [mul_comm] using norm_setIntegral_le_of_norm_le_const (hS n).2.2 (fun x _ => hC x)
    obtain ⟨l, _, hl⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (a f)) (by
      change ∀ᶠ n in (U : Filter ℕ), a f n ∈ Icc (-C) C
      exact Eventually.of_forall hbound)
    exact le_nhds_lim ⟨l, hl⟩
  have htrans (g : G) {T : Set G} (hT : MeasurableSet T) (f : G → ℝ) :
      (∫ x in T, f (g * x) ∂μ) = ∫ x in g • T, f x ∂μ := by
    rw [← integral_indicator hT, ← integral_indicator (hT.const_smul g),
      ← integral_mul_left_eq_self ((g • T).indicator f) g]
    congr 1
    funext x
    by_cases hx : x ∈ T
    · have hg : g * x ∈ g • T := Set.smul_mem_smul_set hx
      simp [hx, hg]
    · have hg : g * x ∉ g • T := fun h => hx (Set.smul_mem_smul_set_iff.mp h)
      simp [hx, hg]
  refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : a (1 : G → ℝ) = fun _ => 1 := by
      funext n
      change (∫ _ in S n, (1 : ℝ) ∂μ) / μ.real (S n) = 1
      simp [(hm n).ne']
    exact tendsto_nhds_unique (hm_lim _ ⟨measurable_const, 1, by simp⟩) (h.symm ▸ tendsto_const_nhds)
  · intro f g hf hg
    obtain ⟨C, hC⟩ := hf.2
    obtain ⟨D, hD⟩ := hg.2
    have hfg : boundedMeasurable (f + g) :=
      ⟨hf.1.add hg.1, C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
    apply tendsto_nhds_unique (hm_lim _ hfg)
    convert (hm_lim f hf).add (hm_lim g hg) using 1
    funext n
    change (∫ x in S n, f x + g x ∂μ) / _ = _
    simp only [a, integral_add (integrable hf (hS n).2.2) (integrable hg (hS n).2.2), add_div]
  · intro c f hf
    obtain ⟨C, hC⟩ := hf.2
    have hcf : boundedMeasurable (c • f) :=
      ⟨measurable_const.mul hf.1, ‖c‖ * C, fun x => by
        simpa [Pi.smul_apply, norm_mul] using mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)⟩
    apply tendsto_nhds_unique (hm_lim _ hcf)
    convert (hm_lim f hf).const_mul c using 1
    funext n
    change (∫ x in S n, c * f x ∂μ) / _ = _
    rw [integral_const_mul, mul_div_assoc]
  · intro f hf hnonneg
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hm_lim _ hf)
      (fun n => div_nonneg (integral_nonneg hnonneg) (hm n).le)
  · intro g f hf
    obtain ⟨C, hC⟩ := hf.2
    have hpositive : 0 ≤ C := (norm_nonneg (f 1)).trans (hC 1)
    let fg : G → ℝ := fun x => f (g * x)
    have hfg : boundedMeasurable fg := ⟨hf.1.comp (measurable_const_mul g), C, fun x => hC (g * x)⟩
    have hb (n : ℕ) : ‖a fg n - a f n‖ ≤
        (2 * C) * (μ.real ((g • S n) ∆ S n) / μ.real (S n)) := by
      let T := g • S n
      have ht : MeasurableSet T := (hS n).1.const_smul g
      have hT : μ T < ⊤ := by
        change μ (g • S n) < ⊤
        simpa [measure_smul] using (hS n).2.2
      have hd₁ : μ (T \ S n) < ⊤ := (measure_mono sdiff_subset).trans_lt hT
      have hd₂ : μ (S n \ T) < ⊤ := (measure_mono sdiff_subset).trans_lt (hS n).2.2
      have hD : μ (T ∆ S n) < ⊤ := measure_union_lt_top hd₁ hd₂
      have h1 := integral_inter_add_sdiff (hS n).1 (integrable hf hT)
      have h2 := integral_inter_add_sdiff ht (integrable hf (hS n).2.2)
      rw [inter_comm (S n) T] at h2
      have hd : (∫ x in T, f x ∂μ) - (∫ x in S n, f x ∂μ) =
          (∫ x in T \ S n, f x ∂μ) - (∫ x in S n \ T, f x ∂μ) := by linarith
      have hbound₁ := norm_setIntegral_le_of_norm_le_const hd₁ (fun x _ => hC x)
      have hbound₂ := norm_setIntegral_le_of_norm_le_const hd₂ (fun x _ => hC x)
      have hsub₁ : μ.real (T \ S n) ≤ μ.real (T ∆ S n) :=
        measureReal_mono subset_union_left hD.ne
      have hsub₂ : μ.real (S n \ T) ≤ μ.real (T ∆ S n) :=
        measureReal_mono subset_union_right hD.ne
      change ‖(∫ x in S n, f (g * x) ∂μ) / μ.real (S n) -
        (∫ x in S n, f x ∂μ) / μ.real (S n)‖ ≤ _
      rw [htrans g (hS n).1, ← sub_div, hd, norm_div, Real.norm_eq_abs (μ.real (S n)),
        abs_of_pos (hm n), ← mul_div_assoc]
      apply (div_le_div_iff_of_pos_right (hm n)).2
      refine (norm_sub_le _ _).trans ?_
      change _ ≤ 2 * C * μ.real (T ∆ S n)
      calc
        _ ≤ C * μ.real (T ∆ S n) + C * μ.real (T ∆ S n) :=
          add_le_add (hbound₁.trans (mul_le_mul_of_nonneg_left hsub₁ hpositive))
            (hbound₂.trans (mul_le_mul_of_nonneg_left hsub₂ hpositive))
        _ = _ := by ring
    have ho : Tendsto (fun n => (2 * C) * (μ.real ((g • S n) ∆ S n) / μ.real (S n)))
        U (𝓝 0) := by
      simpa using ((hfolner g).mono_left (Ultrafilter.of_le _)).const_mul (2 * C)
    have hz : Tendsto (fun n => a fg n - a f n) U (𝓝 0) :=
      squeeze_zero_norm' (Eventually.of_forall hb) ho
    exact sub_eq_zero.mp (tendsto_nhds_unique ((hm_lim fg hfg).sub (hm_lim f hf)) hz)
  · intro f g hf hg heq
    have he : a f = a g := by
      funext n
      unfold a
      rw [setIntegral_congr_ae (hS n).1 (heq.mono (fun _ hx _ => hx))]
    exact tendsto_nhds_unique (hm_lim f hf) (he.symm ▸ hm_lim g hg)

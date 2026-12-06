import OMAStatements.S_arxiv_2106_11556
import Mathlib

/-!
Let `G s = y s - a s - ∫₀ˢ μ (y x) dx`. Near any point `x₀ ∈ (0, t)` choose `p` with
`F p (y x₀) ≤ μ (y x₀)`; by continuity `F p (y x) - μ (y x) < r / 2` close to `x₀`, so the
hypothesis on increments gives right slopes of `G` below `r` for every `r > 0`. The comparison
lemma `image_le_of_liminf_slope_right_lt_deriv_boundary'` then gives `G t ≤ G δ + ε` on `[δ, t]`,
hence `G t ≤ G δ` for all `δ ∈ (0, t)`, and letting `δ → 0⁺` gives `G t ≤ G 0 = y 0`.
-/

open Set Filter Topology MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11556.main := by
  intro T a _ y μ F hy hy₀ _ hF _ _ hμ _ hinc henv t ht0 htT
  have hyc : ContinuousOn y (Icc 0 t) := hy.mono (Icc_subset_Icc_right htT.le)
  have hmaps : MapsTo y (Icc 0 t) (Ici 0) := fun x hx => hy₀ x ⟨hx.1, hx.2.trans htT.le⟩
  have hmc : ContinuousOn (fun x => μ (y x)) (Icc 0 t) := hμ.comp hyc hmaps
  have hFc : ∀ p ≥ 2, ContinuousOn (fun x => F p (y x)) (Icc 0 t) := fun p hp =>
    hF.comp (continuousOn_const.prodMk hyc) (fun x hx => ⟨hp, hmaps hx⟩)
  have hprim : ContinuousOn (fun s => ∫ x in (0 : ℝ)..s, μ (y x)) (Icc 0 t) := by
    have h1 : IntegrableOn (fun x => μ (y x)) (uIcc 0 t) := by
      rw [uIcc_of_le ht0.le]
      exact hmc.integrableOn_Icc
    have := intervalIntegral.continuousOn_primitive_interval h1
    rwa [uIcc_of_le ht0.le] at this
  obtain ⟨G, hGv⟩ : ∃ G : ℝ → ℝ, ∀ s, G s = y s - a * s - ∫ x in (0 : ℝ)..s, μ (y x) :=
    ⟨_, fun _ => rfl⟩
  have hGc : ContinuousOn G (Icc 0 t) := by
    have e : G = fun s => y s - a * s - ∫ x in (0 : ℝ)..s, μ (y x) := funext hGv
    rw [e]
    exact (hyc.sub (continuousOn_const.mul continuousOn_id)).sub hprim
  have hloc : ∀ x0, 0 < x0 → x0 < t → ∀ r, 0 < r → ∃ᶠ z in 𝓝[>] x0, slope G x0 z < r := by
    intro x0 hx0 hx0t r hr
    have hx0I : x0 ∈ Icc 0 t := ⟨hx0.le, hx0t.le⟩
    obtain ⟨p, hp, hpμ⟩ := henv (y x0) (hy₀ x0 ⟨hx0.le, (hx0t.trans htT).le⟩)
    have hca : ContinuousAt (fun x => F p (y x) - μ (y x)) x0 :=
      ((hFc p hp).sub hmc).continuousAt (Icc_mem_nhds hx0 hx0t)
    have hev : ∀ᶠ x in 𝓝 x0, F p (y x) - μ (y x) < r / 2 :=
      Filter.Tendsto.eventually hca
        (gt_mem_nhds (show F p (y x0) - μ (y x0) < r / 2 by linarith))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hev.and (Ioo_mem_nhds hx0 hx0t))
    apply Filter.Eventually.frequently
    apply Filter.mem_of_superset (Ioo_mem_nhdsGT (show x0 < x0 + ε by linarith))
    intro z hz
    show slope G x0 z < r
    have hclose : ∀ x ∈ Icc x0 z, F p (y x) - μ (y x) < r / 2 ∧ x ∈ Ioo 0 t := by
      intro x hx
      apply hball
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2, hz.2]
    have hzt : z ∈ Ioo 0 t := (hclose z ⟨hz.1.le, le_rfl⟩).2
    have h0I : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht0.le⟩
    have hzI : z ∈ Icc 0 t := ⟨hzt.1.le, hzt.2.le⟩
    have hsub : uIcc x0 z ⊆ Icc 0 t := uIcc_subset_Icc hx0I hzI
    have hiF : IntervalIntegrable (fun x => F p (y x)) volume x0 z :=
      ((hFc p hp).mono hsub).intervalIntegrable
    have him : IntervalIntegrable (fun x => μ (y x)) volume x0 z :=
      (hmc.mono hsub).intervalIntegrable
    have him0z : IntervalIntegrable (fun x => μ (y x)) volume 0 z :=
      (hmc.mono (uIcc_subset_Icc h0I hzI)).intervalIntegrable
    have him0x : IntervalIntegrable (fun x => μ (y x)) volume 0 x0 :=
      (hmc.mono (uIcc_subset_Icc h0I hx0I)).intervalIntegrable
    have h1 := hinc x0 z hx0 hz.1 (hzt.2.trans htT) p hp
    have h2 : (∫ x in (0 : ℝ)..z, μ (y x)) - ∫ x in (0 : ℝ)..x0, μ (y x) =
        ∫ x in x0..z, μ (y x) := intervalIntegral.integral_interval_sub_left him0z him0x
    have h3 : (∫ x in x0..z, F p (y x)) - ∫ x in x0..z, μ (y x) ≤ (z - x0) * (r / 2) := by
      rw [← intervalIntegral.integral_sub hiF him]
      have := intervalIntegral.integral_mono_on (f := fun x => F p (y x) - μ (y x))
        (g := fun _ => r / 2) hz.1.le (hiF.sub him) intervalIntegrable_const
        (fun x hx => (hclose x hx).1.le)
      rwa [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hz.1), hGv z, hGv x0]
    linarith [mul_pos (sub_pos.mpr hz.1) hr]
  have hstep : ∀ δ0, 0 < δ0 → δ0 < t → G t ≤ G δ0 := by
    intro δ0 hδ0 hδt
    have hpos : 0 < t - δ0 := sub_pos.mpr hδt
    refine le_of_forall_pos_le_add (fun e he => ?_)
    have hBd : ∀ x, HasDerivAt (fun x => G δ0 + e / (t - δ0) * (x - δ0)) (e / (t - δ0)) x := by
      intro x
      have h := (((hasDerivAt_id' (x := x)).sub_const δ0).const_mul (e / (t - δ0))).const_add
        (G δ0)
      rwa [mul_one] at h
    have key := image_le_of_liminf_slope_right_lt_deriv_boundary' (f := G) (f' := fun _ => 0)
      (hGc.mono (Icc_subset_Icc_left hδ0.le))
      (fun x hx r hr => hloc x (hδ0.trans_le hx.1) hx.2 r hr)
      (B := fun x => G δ0 + e / (t - δ0) * (x - δ0)) (B' := fun _ => e / (t - δ0))
      (by simp) (by fun_prop) (fun x _ => (hBd x).hasDerivWithinAt)
      (fun _ _ _ => div_pos he hpos) (right_mem_Icc.mpr hδt.le)
    have key' : G t ≤ G δ0 + e / (t - δ0) * (t - δ0) := key
    rwa [div_mul_cancel₀ e hpos.ne'] at key'
  have hlim : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) :=
    (hGc 0 ⟨le_rfl, ht0.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsGT ht0) Ioo_subset_Icc_self)
  have hG0 : G t ≤ G 0 :=
    ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT ht0)
      (fun δ hδ => hstep δ hδ.1 hδ.2))
  rw [hGv t, hGv 0, intervalIntegral.integral_same] at hG0
  linarith

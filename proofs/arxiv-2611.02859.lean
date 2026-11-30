import OMAStatements.S_arxiv_2611_02859
import Mathlib

open OMA.S_arxiv_2611_02859

namespace OMA.P_arxiv_2611_02859

open Set Filter Topology

lemma core (G R : ℝ → ℝ) (hG : Continuous G) (hR : Continuous R)
    (hR0 : ∀ t, 0 ≤ R t)
    (hint : ∀ t, 0 ≤ t → R t = ∫ r in (0:ℝ)..t, G (R r))
    (C v₀ : ℝ) (hC : 0 ≤ C) (hv₀ : 0 < v₀)
    (hb : ∀ v, 0 < v → v ≤ v₀ → G v ≤ C * v * Real.log (1 / v)) :
    ∀ t, 0 ≤ t → R t = 0 := by
  have hh : Continuous (fun r => G (R r)) := hG.comp hR
  have hder : ∀ t, 0 < t → HasDerivAt R (G (R t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun u => ∫ r in (0:ℝ)..u, G (R r)) (G (R t)) t :=
      (hh.integral_hasStrictDerivAt 0 t).hasDerivAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with u hu using hint u (le_of_lt hu)
  intro T hT
  by_contra hne
  have hRT : 0 < R T := lt_of_le_of_ne (hR0 T) (Ne.symm hne)
  have hR00 : R 0 = 0 := by rw [hint 0 le_rfl]; simp
  set Z : Set ℝ := Icc 0 T ∩ R ⁻¹' {0} with hZ
  have hZc : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage hR)
  have hZne : Z.Nonempty := ⟨0, ⟨le_rfl, hT⟩, hR00⟩
  set t₀ := sSup Z with ht₀
  have ht₀Z : t₀ ∈ Z := hZc.sSup_mem hZne
  have hRt₀ : R t₀ = 0 := ht₀Z.2
  have ht₀T : t₀ < T := by
    rcases lt_or_eq_of_le ht₀Z.1.2 with h | h
    · exact h
    · rw [h] at hRt₀; exact absurd hRt₀ hne
  have ht₀0 : 0 ≤ t₀ := ht₀Z.1.1
  have hpos : ∀ t ∈ Ioc t₀ T, 0 < R t := by
    intro t ht
    refine lt_of_le_of_ne (hR0 t) (fun h0 => ?_)
    have : t ∈ Z := ⟨⟨by linarith [ht.1], ht.2⟩, h0.symm⟩
    have := le_csSup hZc.bddAbove this
    linarith [ht.1]
  set ε := min v₀ (1 / 2) with hε
  have hεpos : 0 < ε := lt_min hv₀ (by norm_num)
  obtain ⟨δ, hδ, hδR⟩ := Metric.continuous_iff.mp hR t₀ ε hεpos
  set t₂ := min T (t₀ + δ / 2) with ht₂
  have ht₂a : t₀ < t₂ := lt_min ht₀T (by linarith)
  have ht₂b : t₂ ≤ T := min_le_left _ _
  have hsmall : ∀ t ∈ Ioc t₀ t₂, R t < ε := by
    intro t ht
    have h1 : t ≤ t₀ + δ / 2 := le_trans ht.2 (min_le_right _ _)
    have h2 := hδR t (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1])
    rw [Real.dist_eq, hRt₀, sub_zero] at h2
    exact lt_of_abs_lt h2
  set ψ : ℝ → ℝ := fun t => -Real.log (R t) * Real.exp (C * t) with hψ
  have hψder : ∀ t ∈ Ioc t₀ t₂, HasDerivAt ψ
      (-(G (R t) / R t) * Real.exp (C * t) + -Real.log (R t) * (Real.exp (C * t) * C)) t := by
    intro t ht
    have hp := hpos t ⟨ht.1, le_trans ht.2 ht₂b⟩
    have h1 := ((hder t (by linarith [ht.1])).log hp.ne').neg
    have h2 : HasDerivAt (fun t => Real.exp (C * t)) (Real.exp (C * t) * C) t := by
      simpa using ((hasDerivAt_id t).const_mul C).exp
    exact h1.mul h2
  have hψnn : ∀ t ∈ Ioc t₀ t₂,
      0 ≤ -(G (R t) / R t) * Real.exp (C * t) + -Real.log (R t) * (Real.exp (C * t) * C) := by
    intro t ht
    have hp := hpos t ⟨ht.1, le_trans ht.2 ht₂b⟩
    have hs := hsmall t ht
    have hbd := hb (R t) hp (le_trans hs.le (min_le_left _ _))
    rw [one_div, Real.log_inv] at hbd
    have h3 : G (R t) / R t ≤ C * -Real.log (R t) := by
      rw [div_le_iff₀ hp]; linarith
    have he := Real.exp_pos (C * t)
    nlinarith
  have hmono : MonotoneOn ψ (Ioc t₀ t₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · exact fun t ht => (hψder t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      exact fun t ht => (hψder t ⟨ht.1, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro t ht
      rw [(hψder t ⟨ht.1, ht.2.le⟩).deriv]
      exact hψnn t ⟨ht.1, ht.2.le⟩
  have hlow : ∀ t ∈ Ioc t₀ t₂, Real.exp (-ψ t₂) ≤ R t := by
    intro t ht
    have hp := hpos t ⟨ht.1, le_trans ht.2 ht₂b⟩
    have hs := hsmall t ht
    have hm := hmono ht ⟨ht₂a, le_rfl⟩ ht.2
    have hlog : Real.log (R t) < 0 :=
      Real.log_neg hp (lt_of_lt_of_le hs (le_trans (min_le_right _ _) (by norm_num)))
    have he : 1 ≤ Real.exp (C * t) := Real.one_le_exp (mul_nonneg hC (by linarith [ht.1]))
    have h4 : -Real.log (R t) ≤ ψ t₂ := by
      have : -Real.log (R t) * 1 ≤ -Real.log (R t) * Real.exp (C * t) :=
        mul_le_mul_of_nonneg_left he (by linarith)
      simp only [hψ] at hm ⊢
      linarith
    calc Real.exp (-ψ t₂) ≤ Real.exp (Real.log (R t)) := Real.exp_le_exp.mpr (by linarith)
      _ = R t := Real.exp_log hp
  have hlim : Tendsto R (𝓝[>] t₀) (𝓝 (R t₀)) := (hR.tendsto t₀).mono_left nhdsWithin_le_nhds
  have hge : Real.exp (-ψ t₂) ≤ R t₀ := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT ht₂a] with t ht using hlow t ht
  rw [hRt₀] at hge
  exact absurd hge (not_le.mpr (Real.exp_pos _))

lemma logcase (g S : ℝ → ℝ) (hg : ContinuousOn g (Set.Ici 0))
    (C v₀ : ℝ) (hC : 0 ≤ C) (hv₀ : 0 < v₀)
    (hb : ∀ v, 0 < v → v ≤ v₀ → g v ≤ C * v * Real.log (1 / v))
    (hS : ContinuousOn S (Set.Ici 0)) (hS0 : ∀ t, 0 ≤ t → 0 ≤ S t)
    (hint : ∀ t, 0 ≤ t → S t = ∫ r in (0 : ℝ)..t, g (S r)) :
    ∀ t, 0 ≤ t → S t = 0 := by
  have hmax : Continuous (fun x : ℝ => max x 0) := continuous_id.max continuous_const
  have hG : Continuous (fun v => g (max v 0)) :=
    hg.comp_continuous hmax (fun v => Set.mem_Ici.mpr (le_max_right _ _))
  have hR : Continuous (fun t => S (max t 0)) :=
    hS.comp_continuous hmax (fun v => Set.mem_Ici.mpr (le_max_right _ _))
  have key := core (fun v => g (max v 0)) (fun t => S (max t 0)) hG hR
    (fun t => hS0 _ (le_max_right _ _)) ?_ C v₀ hC hv₀ ?_
  · intro t ht
    have := key t ht
    simpa [max_eq_left ht] using this
  · intro t ht
    simp only [max_eq_left ht]
    rw [hint t ht]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le ht] at hr
    simp only [max_eq_left hr.1, max_eq_left (hS0 r hr.1)]
  · intro v hv hv'
    simp only [max_eq_left hv.le]
    exact hb v hv hv'

end OMA.P_arxiv_2611_02859

open OMA.P_arxiv_2611_02859 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02859.main := by
  intro g S hg hcase hS hS0 hint
  rcases hcase with ⟨M, hM⟩ | ⟨C, v₀, hv₀, hb⟩
  · refine logcase g S hg |M| (Real.exp (-1)) (abs_nonneg _) (Real.exp_pos _) ?_ hS hS0 hint
    intro v hv hv'
    have h1 : 1 ≤ Real.log (1 / v) := by
      rw [one_div, Real.log_inv]
      have := Real.log_le_log hv hv'
      rw [Real.log_exp] at this
      linarith
    calc g v ≤ M * v := hM v hv.le
      _ ≤ |M| * v := mul_le_mul_of_nonneg_right (le_abs_self _) hv.le
      _ = |M| * v * 1 := by ring
      _ ≤ |M| * v * Real.log (1 / v) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg _) hv.le)
  · refine logcase g S hg |C| (min v₀ 1) (abs_nonneg _) (lt_min hv₀ one_pos) ?_ hS hS0 hint
    intro v hv hv'
    have h1 : 0 ≤ Real.log (1 / v) := by
      rw [one_div, Real.log_inv]
      have := Real.log_nonpos hv.le (le_trans hv' (min_le_right _ _))
      linarith
    calc g v ≤ C * v * Real.log (1 / v) := hb v hv (le_trans hv' (min_le_left _ _))
      _ = C * (v * Real.log (1 / v)) := by ring
      _ ≤ |C| * (v * Real.log (1 / v)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hv.le h1)
      _ = |C| * v * Real.log (1 / v) := by ring

import OMAStatements.S_arxiv_2611_02859
import Mathlib

namespace OMA.S_arxiv_2611_02859

private lemma hasDerivAt_S {g S : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) (hS : ContinuousOn S (Set.Ici 0))
    (hSnn : ∀ t, 0 ≤ t → 0 ≤ S t)
    (hSint : ∀ t, 0 ≤ t → S t = ∫ r in (0 : ℝ)..t, g (S r))
    {t : ℝ} (ht : 0 < t) : HasDerivAt S (g (S t)) t := by
  have hcomp : ContinuousOn (fun r => g (S r)) (Set.Ici 0) :=
    hg.comp hS (fun r hr => hSnn r hr)
  have hint : IntervalIntegrable (fun r => g (S r)) MeasureTheory.volume 0 t :=
    (hcomp.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le
  have hcont_at : ContinuousAt (fun r => g (S r)) t :=
    hcomp.continuousAt (Ici_mem_nhds ht)
  have hsm := (hcomp.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi
    (μ := MeasureTheory.volume) t ht
  have hd := intervalIntegral.integral_hasDerivAt_right hint hsm hcont_at
  have hev : S =ᶠ[nhds t] (fun x => ∫ r in (0 : ℝ)..x, g (S r)) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact hSint x (le_of_lt hx)
  exact hd.congr_of_eventuallyEq hev

private theorem w_main : ∀ (g S : ℝ → ℝ),
    ContinuousOn g (Set.Ici 0) →
    ((∃ M : ℝ, ∀ v, 0 ≤ v → g v ≤ M * v) ∨
      (∃ C v₀ : ℝ, 0 < v₀ ∧ ∀ v, 0 < v → v ≤ v₀ → g v ≤ C * v * Real.log (1 / v))) →
    ContinuousOn S (Set.Ici 0) →
    (∀ t, 0 ≤ t → 0 ≤ S t) →
    (∀ t, 0 ≤ t → S t = ∫ r in (0 : ℝ)..t, g (S r)) →
    ∀ t, 0 ≤ t → S t = 0 := by
  intro g S hg hbound hS hSnn hSint
  have hS0 : S 0 = 0 := by
    rw [hSint 0 le_rfl, intervalIntegral.integral_same]
  rcases hbound with ⟨M, hM⟩ | ⟨C, v₀, hv₀, hC⟩
  · intro t ht
    set M' : ℝ := max M 0
    have hM' : ∀ v, 0 ≤ v → g v ≤ M' * v := fun v hv =>
      le_trans (hM v hv) (mul_le_mul_of_nonneg_right (le_max_left M 0) hv)
    let F : ℝ → ℝ := fun r => Real.exp (-M' * r) * S r
    have hFcont : ContinuousOn F (Set.Ici 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hS
    have hFderiv : ∀ r ∈ interior (Set.Ici (0 : ℝ)),
        HasDerivWithinAt F (Real.exp (-M' * r) * (g (S r) - M' * S r)) (interior (Set.Ici 0)) r := by
      intro r hr
      rw [interior_Ici] at hr
      have hdS := hasDerivAt_S hg hS hSnn hSint hr
      have hdE : HasDerivAt (fun x : ℝ => Real.exp (-M' * x)) (-M' * Real.exp (-M' * r)) r := by
        have h1 : HasDerivAt (fun x : ℝ => -M' * x) (-M') r := by
          simpa using (hasDerivAt_id r).const_mul (-M')
        exact ((Real.hasDerivAt_exp _).comp r h1).congr_deriv (by ring)
      have hdF : HasDerivAt F (Real.exp (-M' * r) * (g (S r) - M' * S r)) r :=
        (hdE.mul hdS).congr_deriv (by ring)
      exact hdF.hasDerivWithinAt
    have hFanti : AntitoneOn F (Set.Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hFcont hFderiv fun r hr => by
        rw [interior_Ici] at hr
        have h1 := hM' (S r) (hSnn r hr.le)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)
    have hFle : F t ≤ F 0 := hFanti (Set.self_mem_Ici) ht ht
    have hF0 : F 0 = 0 := by simp [F, hS0]
    rw [hF0] at hFle
    have hle0 : S t ≤ 0 := nonpos_of_mul_nonpos_right hFle (Real.exp_pos _)
    linarith [hSnn t ht]
  · intro t₁ ht₁
    by_contra hne
    have hSt₁ : 0 < S t₁ := lt_of_le_of_ne (hSnn t₁ ht₁) (Ne.symm hne)
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁ (fun h => by rw [← h, hS0] at hSt₁; linarith)
    let A : Set ℝ := {t ∈ Set.Icc 0 t₁ | S t = 0}
    have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, ht₁⟩, hS0⟩
    have hAbdd : BddAbove A := ⟨t₁, fun x hx => hx.1.2⟩
    let t₀ : ℝ := sSup A
    have hAclosed : IsClosed A := by
      have h1 : A = Set.Icc 0 t₁ ∩ S ⁻¹' {0} := rfl
      rw [h1]
      exact (hS.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have ht₀A : t₀ ∈ A := hAclosed.csSup_mem ⟨0, h0A⟩ hAbdd
    have ht₀_ge : 0 ≤ t₀ := ht₀A.1.1
    have ht₀_le : t₀ ≤ t₁ := ht₀A.1.2
    have hSt₀ : S t₀ = 0 := ht₀A.2
    have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_le (fun h => by rw [h] at hSt₀; linarith)
    have hSpos : ∀ t ∈ Set.Ioc t₀ t₁, 0 < S t := by
      intro t ht
      have hnn := hSnn t (le_trans ht₀_ge ht.1.le)
      refine lt_of_le_of_ne hnn fun heq => ?_
      have htA : t ∈ A := ⟨⟨le_trans ht₀_ge ht.1.le, ht.2⟩, heq.symm⟩
      have := le_csSup hAbdd htA
      linarith [ht.1]
    set η : ℝ := min v₀ (Real.exp (-1))
    have hη_pos : 0 < η := lt_min hv₀ (Real.exp_pos _)
    have hScont0 : ContinuousWithinAt S (Set.Ici 0) t₀ := hS t₀ ht₀_ge
    have hball := Metric.continuousWithinAt_iff.mp hScont0 η hη_pos
    obtain ⟨δ, hδpos, hδ⟩ := hball
    let t₂ : ℝ := min t₁ (t₀ + δ / 2)
    have ht₀_lt2 : t₀ < t₂ := lt_min ht₀_lt (by linarith)
    have ht₂_le1 : t₂ ≤ t₁ := min_le_left _ _
    have hS_small : ∀ t ∈ Set.Ioc t₀ t₂, 0 < S t ∧ S t ≤ v₀ ∧ S t ≤ Real.exp (-1) := by
      intro t ht
      have hp : 0 < S t := hSpos t ⟨ht.1, le_trans ht.2 ht₂_le1⟩
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]
        linarith [ht.2, min_le_right t₁ (t₀ + δ / 2)]
      have hSdist := hδ (le_trans ht₀_ge ht.1.le) hdist
      rw [Real.dist_eq, hSt₀, sub_zero, abs_of_pos hp] at hSdist
      exact ⟨hp, le_trans hSdist.le (min_le_left _ _), le_trans hSdist.le (min_le_right _ _)⟩
    set C' : ℝ := max C 0
    let H : ℝ → ℝ := fun t => Real.log (-Real.log (S t)) + C' * t
    have hH_le : ∀ t ∈ Set.Ioo t₀ t₂, H t ≤ H t₂ := by
      intro t ht
      have hsub : Set.Icc t t₂ ⊆ Set.Ioc t₀ t₂ := fun x hx => ⟨lt_of_lt_of_le ht.1 hx.1, hx.2⟩
      have hHderiv : ∀ x ∈ Set.Icc t t₂,
          HasDerivAt H (g (S x) / (S x * Real.log (S x)) + C') x := by
        intro x hx
        have hxs := hS_small x (hsub hx)
        have hxpos : 0 < x := lt_of_le_of_lt ht₀_ge (hsub hx).1
        have hdS := hasDerivAt_S hg hS hSnn hSint hxpos
        have hlog_le : Real.log (S x) ≤ -1 := by
          have := Real.log_le_log hxs.1 hxs.2.2
          rwa [Real.log_exp] at this
        have hlog_neg : Real.log (S x) < 0 := by linarith
        have hneg_pos : 0 < -Real.log (S x) := by linarith
        have hd1 : HasDerivAt (fun y => Real.log (S y)) (g (S x) / S x) x :=
          hdS.log hxs.1.ne'
        have hd2 : HasDerivAt (fun y => -Real.log (S y)) (-(g (S x) / S x)) x := hd1.neg
        have hd3 : HasDerivAt (fun y => Real.log (-Real.log (S y)))
            ((-(g (S x) / S x)) / (-Real.log (S x))) x := hd2.log hneg_pos.ne'
        have hd4 : HasDerivAt (fun y => C' * y) C' x := by
          simpa using (hasDerivAt_id x).const_mul C'
        exact (hd3.add hd4).congr_deriv (by field_simp [hxs.1.ne', hlog_neg.ne'])
      have hHcont : ContinuousOn H (Set.Icc t t₂) :=
        fun x hx => (hHderiv x hx).continuousAt.continuousWithinAt
      have hHmono : MonotoneOn H (Set.Icc t t₂) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t t₂) hHcont
          (fun x hx => (hHderiv x (interior_subset hx)).hasDerivWithinAt) fun x hx => by
            have hxs := hS_small x (hsub (interior_subset hx))
            have hlog_le : Real.log (S x) ≤ -1 := by
              have := Real.log_le_log hxs.1 hxs.2.2
              rwa [Real.log_exp] at this
            have hlog_neg : Real.log (S x) < 0 := by linarith
            have hg_le : g (S x) ≤ C' * S x * (-Real.log (S x)) := by
              have h1 := hC (S x) hxs.1 hxs.2.1
              rw [one_div, Real.log_inv] at h1
              have h2 : C * S x * (-Real.log (S x)) ≤ C' * S x * (-Real.log (S x)) := by
                have hpos : 0 ≤ S x * (-Real.log (S x)) := mul_nonneg hxs.1.le (by linarith)
                nlinarith [le_max_left C 0]
              linarith
            have hden : S x * Real.log (S x) < 0 := mul_neg_of_pos_of_neg hxs.1 hlog_neg
            have hdiv : -C' ≤ g (S x) / (S x * Real.log (S x)) := by
              rw [le_div_iff_of_neg hden]
              linarith
            linarith
      exact hHmono (Set.left_mem_Icc.mpr ht.2.le) (Set.right_mem_Icc.mpr ht.2.le) ht.2.le
    set B : ℝ := H t₂ - C' * t₀
    set ε : ℝ := Real.exp (-Real.exp (B + 1))
    have hεpos : 0 < ε := Real.exp_pos _
    obtain ⟨δ', hδ'pos, hδ'⟩ := Metric.continuousWithinAt_iff.mp hScont0 ε hεpos
    let t : ℝ := min ((t₀ + t₂) / 2) (t₀ + δ' / 2)
    have ht_mem : t ∈ Set.Ioo t₀ t₂ := by
      constructor
      · exact lt_min (by linarith) (by linarith)
      · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hSt_pos : 0 < S t := (hS_small t ⟨ht_mem.1, ht_mem.2.le⟩).1
    have hdist' : dist t t₀ < δ' := by
      rw [Real.dist_eq, abs_of_pos (by linarith [ht_mem.1])]
      linarith [min_le_right ((t₀ + t₂) / 2) (t₀ + δ' / 2)]
    have hSt_lt : S t < ε := by
      have h1 := hδ' (le_trans ht₀_ge ht_mem.1.le) hdist'
      rwa [Real.dist_eq, hSt₀, sub_zero, abs_of_pos hSt_pos] at h1
    have hlog1 : Real.log (S t) < -Real.exp (B + 1) := by
      have := Real.log_lt_log hSt_pos hSt_lt
      rwa [Real.log_exp] at this
    have hlog2 : B + 1 < Real.log (-Real.log (S t)) := by
      have := Real.log_lt_log (Real.exp_pos (B + 1)) (by linarith : Real.exp (B + 1) < -Real.log (S t))
      rwa [Real.log_exp] at this
    have hbound_t := hH_le t ht_mem
    have hC'nn : 0 ≤ C' := le_max_right C 0
    have : C' * t₀ ≤ C' * t := mul_le_mul_of_nonneg_left ht_mem.1.le hC'nn
    simp only [H, B] at hbound_t hlog2
    linarith

end OMA.S_arxiv_2611_02859

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02859.main := OMA.S_arxiv_2611_02859.w_main

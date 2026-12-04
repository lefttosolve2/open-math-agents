import OMAStatements.S_arxiv_2605_16906

open MeasureTheory OMA.S_arxiv_2605_16906

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_16906.main := by
  intro D d adj f ε hε hbdd x y hxy s hs
  let Δ : ℝ := sSup (neighborDistances adj f)
  let b : ℝ := Δ / ε
  have h0_mem : (0 : ℝ) ∈ neighborDistances adj f := Set.mem_insert 0 _
  have hxy_mem : l1Dist (f x) (f y) ∈ neighborDistances adj f :=
    Set.mem_insert_of_mem 0 ⟨x, y, hxy, rfl⟩
  have hΔ_nonneg : 0 ≤ Δ := le_csSup hbdd h0_mem
  have hdist_le : l1Dist (f x) (f y) ≤ Δ := le_csSup hbdd hxy_mem
  have hexp_ge1 : (1 : ENNReal) ≤ ENNReal.ofReal (Real.exp ε) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le)
  unfold laplaceRelease
  change (if b = 0 then Measure.dirac (f x) else volume.withDensity (laplaceDensity b (f x))) s ≤
    ENNReal.ofReal (Real.exp ε) *
      (if b = 0 then Measure.dirac (f y) else volume.withDensity (laplaceDensity b (f y))) s
  by_cases hb0 : b = 0
  · rw [if_pos hb0, if_pos hb0]
    have hΔ0 : Δ = 0 := by
      have : Δ / ε = 0 := hb0
      exact (div_eq_zero_iff.mp this).resolve_right hε.ne'
    have hfx_eq : f x = f y := by
      funext i
      have hsum0 : l1Dist (f x) (f y) ≤ 0 := hΔ0 ▸ hdist_le
      have hterm_le : |f x i - f y i| ≤ l1Dist (f x) (f y) := by
        unfold l1Dist
        exact Finset.single_le_sum (f := fun j => |f x j - f y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hterm_le.trans hsum0) (abs_nonneg _)))
    rw [hfx_eq]
    calc Measure.dirac (f y) s = 1 * Measure.dirac (f y) s := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε) * Measure.dirac (f y) s :=
          mul_le_mul_of_nonneg_right hexp_ge1 zero_le
  · rw [if_neg hb0, if_neg hb0]
    have hb_pos : 0 < b := lt_of_le_of_ne (div_nonneg hΔ_nonneg hε.le) (Ne.symm hb0)
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    have hpt : ∀ z : Fin d → ℝ,
        laplaceDensity b (f x) z ≤ ENNReal.ofReal (Real.exp ε) * laplaceDensity b (f y) z := by
      intro z
      unfold laplaceDensity
      rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri : l1Dist z (f y) - l1Dist z (f x) ≤ l1Dist (f x) (f y) := by
        unfold l1Dist
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have := abs_sub_le (z i) (f x i) (f y i)
        linarith
      have htriΔ : l1Dist z (f y) - l1Dist z (f x) ≤ ε * b := by
        have hεb : ε * b = Δ := mul_div_cancel₀ Δ hε.ne'
        linarith
      have harg : -l1Dist z (f x) / b ≤ ε + -l1Dist z (f y) / b := by
        have hdiv := div_le_div_of_nonneg_right htriΔ hb_pos.le
        rw [mul_div_cancel_right₀ ε hb_pos.ne', sub_div] at hdiv
        rw [neg_div, neg_div]
        linarith
      have hexp_le : Real.exp (-l1Dist z (f x) / b) ≤
          Real.exp ε * Real.exp (-l1Dist z (f y) / b) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr harg
      have hcoef : 0 ≤ (2 * b)⁻¹ ^ d := by positivity
      calc (2 * b)⁻¹ ^ d * Real.exp (-l1Dist z (f x) / b)
          ≤ (2 * b)⁻¹ ^ d * (Real.exp ε * Real.exp (-l1Dist z (f y) / b)) :=
            mul_le_mul_of_nonneg_left hexp_le hcoef
        _ = Real.exp ε * ((2 * b)⁻¹ ^ d * Real.exp (-l1Dist z (f y) / b)) := by ring
    calc ∫⁻ z in s, laplaceDensity b (f x) z
        ≤ ∫⁻ z in s, ENNReal.ofReal (Real.exp ε) * laplaceDensity b (f y) z :=
          setLIntegral_mono' hs fun z _ => hpt z
      _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ z in s, laplaceDensity b (f y) z :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

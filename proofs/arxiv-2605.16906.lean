import OMAStatements.S_arxiv_2605_16906

namespace OMA.P_arxiv_2605_16906

open OMA.S_arxiv_2605_16906 MeasureTheory
open scoped BigOperators ENNReal

theorem solution : ∀ {D : Type*} {d : ℕ} (adj : D → D → Prop) (f : D → Fin d → ℝ)
    (ε : ℝ), 0 < ε → BddAbove (neighborDistances adj f) →
    ∀ x y, adj x y → ∀ s, MeasurableSet s →
      laplaceRelease (sSup (neighborDistances adj f) / ε) (f x) s ≤
        ENNReal.ofReal (Real.exp ε) * laplaceRelease (sSup (neighborDistances adj f) / ε) (f y) s := by
  intro D d adj f ε hε hbdd x y hxy s hs
  let Δ : ℝ := sSup (neighborDistances adj f)
  let b : ℝ := Δ / ε
  have h0_mem : (0 : ℝ) ∈ neighborDistances adj f := Set.mem_insert 0 _
  have hxy_mem : l1Dist (f x) (f y) ∈ neighborDistances adj f :=
    Set.mem_insert_of_mem 0 ⟨x, y, hxy, rfl⟩
  have hΔ_nn : 0 ≤ Δ := le_csSup hbdd h0_mem
  have hdist_le : l1Dist (f x) (f y) ≤ Δ := le_csSup hbdd hxy_mem
  have hb_nn : 0 ≤ b := div_nonneg hΔ_nn hε.le
  unfold laplaceRelease
  change (if b = 0 then Measure.dirac (f x) else volume.withDensity (laplaceDensity b (f x))) s ≤
    ENNReal.ofReal (Real.exp ε) *
      (if b = 0 then Measure.dirac (f y) else volume.withDensity (laplaceDensity b (f y))) s
  by_cases hb0 : b = 0
  · rw [if_pos hb0, if_pos hb0]
    have hΔ0 : Δ = 0 := by
      have : Δ / ε = 0 := hb0
      exact (div_eq_zero_iff.mp this).resolve_right hε.ne'
    have hdist0 : l1Dist (f x) (f y) = 0 := by
      have hnn : 0 ≤ l1Dist (f x) (f y) := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
    have hfxy : f x = f y := by
      funext i
      have hterm : |f x i - f y i| = 0 := by
        have hle : |f x i - f y i| ≤ ∑ j : Fin d, |f x j - f y j| :=
          Finset.single_le_sum (f := fun j => |f x j - f y j|)
            (fun j _ => abs_nonneg _) (Finset.mem_univ i)
        have h0 : ∑ j : Fin d, |f x j - f y j| = 0 := hdist0
        linarith [abs_nonneg (f x i - f y i)]
      exact sub_eq_zero.mp (abs_eq_zero.mp hterm)
    rw [hfxy]
    have hexp_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le)
    calc Measure.dirac (f y) s = 1 * Measure.dirac (f y) s := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε) * Measure.dirac (f y) s :=
          mul_le_mul_of_nonneg_right hexp_ge zero_le
  · rw [if_neg hb0, if_neg hb0, withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
    have htri : l1Dist z (f y) - l1Dist z (f x) ≤ l1Dist (f x) (f y) := by
      unfold l1Dist
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := abs_sub_le (z i) (f x i) (f y i)
      linarith
    have hdiv_le : -l1Dist z (f x) / b ≤ ε + (-l1Dist z (f y) / b) := by
      have h1 : l1Dist z (f y) - l1Dist z (f x) ≤ b * ε := by
        have : b * ε = Δ := div_mul_cancel₀ Δ hε.ne'
        linarith
      have h2 : (l1Dist z (f y) - l1Dist z (f x)) / b ≤ ε := by
        rw [div_le_iff₀ hb_pos]
        linarith
      linarith [sub_div (l1Dist z (f y)) (l1Dist z (f x)) b,
        neg_div b (l1Dist z (f x)), neg_div b (l1Dist z (f y))]
    have hpt : (2 * b)⁻¹ ^ d * Real.exp (-l1Dist z (f x) / b) ≤
        Real.exp ε * ((2 * b)⁻¹ ^ d * Real.exp (-l1Dist z (f y) / b)) := by
      have hpref : 0 ≤ (2 * b)⁻¹ ^ d := by positivity
      calc (2 * b)⁻¹ ^ d * Real.exp (-l1Dist z (f x) / b)
          ≤ (2 * b)⁻¹ ^ d * Real.exp (ε + (-l1Dist z (f y) / b)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv_le) hpref
        _ = Real.exp ε * ((2 * b)⁻¹ ^ d * Real.exp (-l1Dist z (f y) / b)) := by
            rw [Real.exp_add]; ring
    unfold laplaceDensity
    rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
    exact ENNReal.ofReal_le_ofReal hpt

end OMA.P_arxiv_2605_16906

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_16906.main := @OMA.P_arxiv_2605_16906.solution

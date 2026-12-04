import OMAStatements.S_arxiv_2605_16906

open MeasureTheory OMA.S_arxiv_2605_16906 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_16906.main := by
  intro D d adj f ε hε hbdd x y hadj s hs
  set Δ := sSup (neighborDistances adj f) with hΔdef
  have hΔ0 : 0 ≤ Δ := le_csSup hbdd (Set.mem_insert 0 _)
  have hxy : l1Dist (f x) (f y) ≤ Δ :=
    le_csSup hbdd (Set.mem_insert_of_mem _ ⟨x, y, hadj, rfl⟩)
  have htri : ∀ z : Fin d → ℝ, l1Dist z (f y) ≤ l1Dist z (f x) + l1Dist (f x) (f y) := by
    intro z
    unfold l1Dist
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _
  have hexp1 : (1 : ENNReal) ≤ ENNReal.ofReal (Real.exp ε) :=
    ENNReal.one_le_ofReal.2 (Real.one_le_exp hε.le)
  unfold laplaceRelease
  split_ifs with hb
  · have hΔz : Δ = 0 := by
      rcases (div_eq_zero_iff.1 hb) with h | h
      · exact h
      · exact absurd h hε.ne'
    have hz : l1Dist (f x) (f y) = 0 := le_antisymm (hΔz ▸ hxy) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    have hfeq : f x = f y := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (f x i - f y i))).1 hz i
        (Finset.mem_univ i)
      exact sub_eq_zero.1 (abs_eq_zero.1 this)
    rw [hfeq]
    exact le_mul_of_one_le_left (by positivity) hexp1
  · have hbpos : 0 < Δ / ε := lt_of_le_of_ne (div_nonneg hΔ0 hε.le) (Ne.symm hb)
    have hεb : ε * (Δ / ε) = Δ := by field_simp
    have hΔne : Δ ≠ 0 := fun h => hb (by rw [h, zero_div])
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro z
    unfold laplaceDensity
    beta_reduce
    rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
    apply ENNReal.ofReal_le_ofReal
    have hc : 0 ≤ (2 * (Δ / ε))⁻¹ ^ d := by positivity
    have hk : -l1Dist z (f x) / (Δ / ε) ≤ ε + -l1Dist z (f y) / (Δ / ε) := by
      have h1 := htri z
      rw [show ε + -l1Dist z (f y) / (Δ / ε) = (ε * (Δ / ε) - l1Dist z (f y)) / (Δ / ε) by
        field_simp; ring]
      rw [div_le_div_iff_of_pos_right hbpos, hεb]
      linarith
    have he : Real.exp (-l1Dist z (f x) / (Δ / ε)) ≤
        Real.exp ε * Real.exp (-l1Dist z (f y) / (Δ / ε)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 hk
    calc (2 * (Δ / ε))⁻¹ ^ d * Real.exp (-l1Dist z (f x) / (Δ / ε))
        ≤ (2 * (Δ / ε))⁻¹ ^ d * (Real.exp ε * Real.exp (-l1Dist z (f y) / (Δ / ε))) :=
          mul_le_mul_of_nonneg_left he hc
      _ = Real.exp ε * ((2 * (Δ / ε))⁻¹ ^ d * Real.exp (-l1Dist z (f y) / (Δ / ε))) := by ring

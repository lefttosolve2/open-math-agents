import OMAStatements.S_arxiv_2605_16906

namespace OMA.Aux_arxiv_2605_16906
open OMA.S_arxiv_2605_16906

lemma l1_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ l1Dist x y :=
  Finset.sum_nonneg fun i _ => abs_nonneg _

lemma l1_tri {d : ℕ} (z x y : Fin d → ℝ) : l1Dist z y ≤ l1Dist z x + l1Dist x y := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _

lemma eq_of_l1_zero {d : ℕ} (x y : Fin d → ℝ) (h : l1Dist x y ≤ 0) : x = y := by
  funext i
  have h0 : l1Dist x y = 0 := le_antisymm h (l1_nonneg x y)
  unfold l1Dist at h0
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (x j - y j))).mp h0 i
    (Finset.mem_univ i)
  have := abs_eq_zero.mp this
  linarith

end OMA.Aux_arxiv_2605_16906

open OMA.Aux_arxiv_2605_16906 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_16906.main := by
  intro D d adj f ε hε hbdd x y hxy s hs
  set R := sSup (OMA.S_arxiv_2605_16906.neighborDistances adj f) with hRdef
  have hR0 : 0 ≤ R := le_csSup hbdd (Set.mem_insert 0 _)
  have hD : OMA.S_arxiv_2605_16906.l1Dist (f x) (f y) ≤ R :=
    le_csSup hbdd (Set.mem_insert_of_mem _ ⟨x, y, hxy, rfl⟩)
  have hexp1 : (1 : ENNReal) ≤ ENNReal.ofReal (Real.exp ε) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε.le)
  unfold OMA.S_arxiv_2605_16906.laplaceRelease
  by_cases hb : R / ε = 0
  · simp only [hb, if_true]
    have hR : R = 0 := by
      rcases div_eq_zero_iff.mp hb with h | h
      · exact h
      · exact absurd h hε.ne'
    have hxy' : f x = f y := eq_of_l1_zero _ _ (hR ▸ hD)
    rw [hxy']
    exact le_mul_of_one_le_left (zero_le) hexp1
  · simp only [hb, if_false]
    have hbpos : 0 < R / ε := lt_of_le_of_ne (div_nonneg hR0 hε.le) (Ne.symm hb)
    have hεb : ε * (R / ε) = R := by field_simp [hε.ne']
    rw [withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    unfold OMA.S_arxiv_2605_16906.laplaceDensity
    rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
    apply ENNReal.ofReal_le_ofReal
    have hC : 0 ≤ (2 * (R / ε))⁻¹ ^ d := by positivity
    have htri := l1_tri z (f x) (f y)
    have hkey : -OMA.S_arxiv_2605_16906.l1Dist z (f x) / (R / ε) ≤
        ε + -OMA.S_arxiv_2605_16906.l1Dist z (f y) / (R / ε) := by
      have h1 : (OMA.S_arxiv_2605_16906.l1Dist z (f y) - OMA.S_arxiv_2605_16906.l1Dist z (f x))
          / (R / ε) ≤ ε := by
        rw [div_le_iff₀ hbpos, hεb]
        linarith
      have h2 : -OMA.S_arxiv_2605_16906.l1Dist z (f x) / (R / ε) =
          (OMA.S_arxiv_2605_16906.l1Dist z (f y) - OMA.S_arxiv_2605_16906.l1Dist z (f x)) / (R / ε)
          + -OMA.S_arxiv_2605_16906.l1Dist z (f y) / (R / ε) := by ring
      rw [h2]
      linarith
    have := Real.exp_le_exp.mpr hkey
    rw [Real.exp_add] at this
    calc (2 * (R / ε))⁻¹ ^ d * Real.exp (-OMA.S_arxiv_2605_16906.l1Dist z (f x) / (R / ε))
        ≤ (2 * (R / ε))⁻¹ ^ d * (Real.exp ε *
            Real.exp (-OMA.S_arxiv_2605_16906.l1Dist z (f y) / (R / ε))) :=
          mul_le_mul_of_nonneg_left this hC
      _ = _ := by ring

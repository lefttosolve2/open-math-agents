import OMAStatements.S_arxiv_2605_16906
import Mathlib

/-!
Let D be the supremum of the neighbour distances; it is nonnegative and bounds the L1 distance
between f x and f y. If the scale is zero, then f x = f y and both laws are the same Dirac mass.
Otherwise the scale b is positive and, by the triangle inequality, the density at f x is at most
exp ε times the density at f y pointwise, since D / b = ε. Integrating over s gives the bound.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_16906.main := by
  intro D d adj f ε hε hbdd x y hadj s hs
  have hΔ0 : 0 ≤ sSup (OMA.S_arxiv_2605_16906.neighborDistances adj f) :=
    le_csSup hbdd (Set.mem_insert _ _)
  have hxy : OMA.S_arxiv_2605_16906.l1Dist (f x) (f y) ≤
      sSup (OMA.S_arxiv_2605_16906.neighborDistances adj f) :=
    le_csSup hbdd (Set.mem_insert_of_mem _ ⟨x, y, hadj, rfl⟩)
  generalize sSup (OMA.S_arxiv_2605_16906.neighborDistances adj f) = Δ at hΔ0 hxy ⊢
  unfold OMA.S_arxiv_2605_16906.laplaceRelease
  by_cases hb : Δ / ε = 0
  · rw [if_pos hb, if_pos hb]
    have hΔ : Δ = 0 := by
      rcases div_eq_zero_iff.mp hb with h | h
      · exact h
      · exact absurd h hε.ne'
    have hsum : ∑ i, |f x i - f y i| = 0 :=
      le_antisymm (hxy.trans hΔ.le) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    have hfe : f x = f y := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)).mp hsum i
        (Finset.mem_univ _)
      exact sub_eq_zero.mp (abs_eq_zero.mp this)
    rw [hfe]
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε.le))
  · rw [if_neg hb, if_neg hb, withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hΔpos : 0 < Δ := lt_of_le_of_ne hΔ0 (fun h => hb (by rw [← h, zero_div]))
    have hbpos : 0 < Δ / ε := div_pos hΔpos hε
    have hεb : ε * (Δ / ε) = Δ := by field_simp
    apply lintegral_mono
    intro z
    unfold OMA.S_arxiv_2605_16906.laplaceDensity
    beta_reduce
    rw [← ENNReal.ofReal_mul (Real.exp_pos ε).le]
    apply ENNReal.ofReal_le_ofReal
    have htri : OMA.S_arxiv_2605_16906.l1Dist z (f y) ≤
        OMA.S_arxiv_2605_16906.l1Dist z (f x) + OMA.S_arxiv_2605_16906.l1Dist (f x) (f y) := by
      unfold OMA.S_arxiv_2605_16906.l1Dist
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _
    have hk : (OMA.S_arxiv_2605_16906.l1Dist z (f y) - OMA.S_arxiv_2605_16906.l1Dist z (f x)) /
        (Δ / ε) ≤ ε := by
      rw [div_le_iff₀ hbpos, hεb]
      linarith
    have heq : -OMA.S_arxiv_2605_16906.l1Dist z (f x) / (Δ / ε) =
        -OMA.S_arxiv_2605_16906.l1Dist z (f y) / (Δ / ε) +
        (OMA.S_arxiv_2605_16906.l1Dist z (f y) - OMA.S_arxiv_2605_16906.l1Dist z (f x)) /
        (Δ / ε) := by ring
    have hu : -OMA.S_arxiv_2605_16906.l1Dist z (f x) / (Δ / ε) ≤
        ε + -OMA.S_arxiv_2605_16906.l1Dist z (f y) / (Δ / ε) := by linarith
    have hA : 0 ≤ (2 * (Δ / ε))⁻¹ ^ d := by positivity
    calc (2 * (Δ / ε))⁻¹ ^ d * Real.exp (-OMA.S_arxiv_2605_16906.l1Dist z (f x) / (Δ / ε))
        ≤ (2 * (Δ / ε))⁻¹ ^ d *
          Real.exp (ε + -OMA.S_arxiv_2605_16906.l1Dist z (f y) / (Δ / ε)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) hA
      _ = Real.exp ε * ((2 * (Δ / ε))⁻¹ ^ d *
          Real.exp (-OMA.S_arxiv_2605_16906.l1Dist z (f y) / (Δ / ε))) := by
          rw [Real.exp_add]
          ring

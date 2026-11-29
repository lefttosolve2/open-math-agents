import InfoTheory.Solutions.PoissonCapacityProof.CellMass
import InfoTheory.Solutions.PoissonCapacityProof.DualUpper
import InfoTheory.Solutions.PoissonCapacityProof.GaussianContradiction
import InfoTheory.Solutions.PoissonCapacityProof.OptimalOutput
import InfoTheory.Solutions.PoissonCapacityProof.PoissonGaussMixLimit
import InfoTheory.Solutions.PoissonCapacityProof.SharpReferenceLower

open scoped BigOperators Topology
open Filter

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity

/-- The number of slots in every finite optimizer, divided by the square-root
    peak, diverges along positive integer square-root peaks. -/
theorem eventually_optimizer_support_gt (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ (k : ℕ) (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
      (∀ i, 0 ≤ pts i ∧ pts i ≤ (m : ℝ)^2) →
      dtpcDiscreteMI 0 k pts w = dtpcCapacity 0 ((m : ℝ)^2) ((m : ℝ)^2) →
      B * (2 * (m : ℝ)) < (k : ℝ) := by
  classical
  by_contra! hbad
  rw [frequently_atTop'] at hbad
  choose M hM k pts w hpts hopt hk using hbad
  have hMtop : Tendsto M atTop atTop := tendsto_atTop_mono (fun n => (hM n).le) tendsto_id
  have hm (n : ℕ) : 0 < M n := (Nat.zero_le n).trans_lt (hM n)
  let H : ℝ := (Real.log (2 * Real.pi) + 1) / 2
  have hlower (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ m : ℕ in atTop, Real.log (2 * (m : ℝ)) - H - ε ≤
        Real.log 2 * dtpcCapacity 0 ((m : ℝ)^2) ((m : ℝ)^2) :=
    tendsto_natCast_atTop_atTop.eventually (frozen_capacity_sharp_lower hε)
  let hx (n : ℕ) (i : Fin (k n)) : 0 ≤ pts n i := (hpts n i).1
  have hflat := tendsto_optimalOutput_flat_of_dual hMtop pts w hx
    (Eventually.of_forall fun n i => (hpts n i).2) (Eventually.of_forall hopt)
    H hlower (fun ε hε => by
      obtain ⟨N, c, hc, h⟩ := poisson_dual_upper hε
      exact ⟨c, hc, N, h.mono fun m h => h.2⟩)
  have hgauss := poissonGaussMix_close_to_uniform_of_output_flat M hMtop pts w hx hflat
  let L : ℕ → ℕ := fun n => 2 * M n
  let z (n : ℕ) (i : Fin (k n)) : ℝ := 2 * Real.sqrt (pts n i)
  have hL_simp (n : ℕ) : (L n : ℝ) = 2 * (M n : ℝ) := by simp [L]
  have hLpos (n : ℕ) : 0 < L n := Nat.mul_pos (by decide) (hm n)
  have hz (n : ℕ) (i : Fin (k n)) : 0 ≤ z n i ∧ z n i ≤ (L n : ℝ) := by
    have ht := Real.sqrt_le_sqrt (hpts n i).2
    rw [Real.sqrt_sq (by positivity : 0 ≤ (M n : ℝ))] at ht
    rw [hL_simp]
    exact ⟨by dsimp [z]; positivity, by dsimp [z]; linarith⟩
  let C : ℝ := Real.exp ((3 / 4 : ℝ) + (H + 1))
  have hl := hMtop.eventually (hlower 1 one_pos)
  have hgrow : ∀ᶠ n in atTop, H + 1 < Real.log (2 * (M n : ℝ)) := by
    have ht : Tendsto (fun n => (M n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hMtop
    exact (Real.tendsto_log_atTop.comp (ht.const_mul_atTop (by norm_num))).eventually
      (eventually_gt_atTop (H + 1))
  have hcell : ∀ᶠ n in atTop, ∀ j : ℤ,
      (∑ i, if ⌊z n i⌋ = j then (w n).pmf i else 0) ≤ C / (L n : ℝ) := by
    filter_upwards [hl, hgrow] with n hln hgn j
    let p := poissonRows (pts n) (hx n)
    let A : ℝ := (M n : ℝ)^2
    have hb := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hI : countableMI (w n) p = Real.log 2 * dtpcCapacity 0 A A := by
      rw [countableMI_eq_frozen, hopt n]
    have hIpos : 0 < countableMI (w n) p := by
      rw [hI]
      change Real.log (2 * (M n : ℝ)) - H - 1 ≤ Real.log 2 * dtpcCapacity 0 A A at hln
      linarith
    have hCpos : 0 < dtpcCapacity 0 A A := by
      rw [hI] at hIpos
      exact pos_of_mul_pos_right hIpos hb.le
    obtain ⟨j₀, hw₀, hx₀⟩ := exists_positive_atom_of_MI_pos (pts n) (hx n) (w n) hIpos
    have hrow (i : Fin (k n)) :
        countableRelativeEntropy (p i).pmf (mixLaw (w n) p).pmf ≤ countableMI (w n) p := by
      rw [hI]
      exact poisson_relative_le_capacity_of_optimal (pts n) (w n) (hpts n) (hopt n)
        hCpos (hx n i) (hpts n i).2
    have hbound := poissonRootCellMass_le (pts n) (hx n) (w n)
      (poissonOutput_pos (pts n) (hx n) (w n) j₀ hw₀ hx₀)
      (fun i => poissonOutput_crossEntropy_summable (pts n) (hx n) (w n) j₀ hw₀ hx₀ (hx n i))
      hrow
    have hlog : Real.log (L n : ℝ) - (H + 1) ≤ countableMI (w n) p := by
      rw [hL_simp, hI]
      change Real.log (2 * (M n : ℝ)) - H - 1 ≤ Real.log 2 * dtpcCapacity 0 A A at hln
      linarith
    have hLreal : 0 < (L n : ℝ) := by exact_mod_cast hLpos n
    simpa only [C, z, poissonRootCellMass, Finset.sum_filter] using
      poissonRootCellMass_le_div hLreal hlog hbound j
  apply (gaussianMixture_not_tendsto_uniform z (fun n => (w n).pmf) B C (by positivity)
    (Eventually.of_forall hLpos)
    (Eventually.of_forall fun n => by simpa only [hL_simp] using hk n)
    (fun n => (w n).nonneg) (fun n => (w n).sum_one) (Eventually.of_forall hz) hcell)
  simpa only [z, hL_simp] using hgauss

/-- The uniform square-root input approaches the finite-input capacity in nats. -/
theorem rootReference_capacity_gap_tendsto_zero :
    Tendsto (fun m : ℕ => Real.log 2 * dtpcCapacity 0 ((m : ℝ)^2) ((m : ℝ)^2) -
      rootReferenceMI (m : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨N, c, hc, hu⟩ := poisson_dual_upper hδ
  have hl := tendsto_natCast_atTop_atTop.eventually
    (rootReferenceMI_sharp_lower_of_limit rootCenteredConditionalEntropy_tendsto hδ)
  filter_upwards [hu, hl] with m hm hml
  let q := squareDualLaw m hm.1 c hc N
  have hq : ∀ y, 0 < q.pmf y := dualPmf_pos _ (by have := hm.1; positivity) hc N
  have hup := frozen_capacity_le_of_dual (sq_nonneg (m : ℝ)) q hq
    (poissonLog_squareDual_summable m hm.1 c hc N) _ hm.2
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm.1
  have hnon := sub_nonneg.mpr (rootReferenceMI_le_capacity hmpos)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnon]
  linarith

/-- Disproof of the frozen catalogue statement. -/
theorem disproof : ¬ InfoTheory.Problems.PoissonChannelDiscreteCapacity.Statement := by
  intro h
  obtain ⟨B, _, hB⟩ := squareOptimizers_of_statement h
  have he := (eventually_optimizer_support_gt B).and (eventually_gt_atTop (0 : ℕ))
  obtain ⟨m, hm, hmpos⟩ := he.exists
  obtain ⟨k, pts, w, hk, hp, ho⟩ := hB m hmpos
  exact (not_lt_of_ge hk) (hm k pts w hp ho)

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity

import InfoTheory.Solutions.PoissonCapacityProof.DualShape
import InfoTheory.Solutions.PoissonCapacityProof.FrozenInterface

open Filter
open scoped BigOperators Topology

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity

/-- For `x ≤ B`, a Poisson row places at least half its mass on counts through `2 B`. -/
theorem poisson_prefix_mass_ge_half {x : ℝ} (hx : 0 ≤ x) (B : ℕ) (hxB : x ≤ (B : ℝ)) :
    1 / 2 ≤ ∑ y ∈ Finset.range (2 * B + 1), poissonTrans 0 x y := by
  let N := 2 * B + 1
  let p := poissonTrans 0 x
  let low (y : ℕ) := if y < N then p y else 0
  have hlow_def (y : ℕ) : low y = (if y < N then p y else 0) := rfl
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hlow_zero (y : ℕ) (hy : y ∉ Finset.range N) : low y = 0 := by
    rw [hlow_def, ite_eq_right (fun h => hy (Finset.mem_range.mpr h))]
  have hlow : Summable low := summable_of_ne_finset_zero hlow_zero
  have hmoment := (poisson_hasSum_mean hx).div_const (N : ℝ)
  have hpoint (y : ℕ) : p y ≤ low y + p y * (y : ℝ) / (N : ℝ) := by
    by_cases hy : y < N
    · rw [hlow_def, ite_eq_left hy]
      exact le_add_of_nonneg_right (div_nonneg
        (mul_nonneg (poisson_nonneg hx y) (Nat.cast_nonneg y)) hN.le)
    · rw [hlow_def, ite_eq_right hy, zero_add, le_div_iff₀ hN]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_not_gt hy)
        (poisson_nonneg hx y)
  have h := (poisson_hasSum_one hx).summable.tsum_le_tsum hpoint
    (hlow.add hmoment.summable)
  rw [(poisson_hasSum_one hx).tsum_eq, hlow.tsum_add hmoment.summable, hmoment.tsum_eq,
    tsum_eq_sum hlow_zero] at h
  have hsum : ∑ y ∈ Finset.range N, low y = ∑ y ∈ Finset.range N, p y :=
    Finset.sum_congr rfl fun y hy => by rw [hlow_def, ite_eq_left (Finset.mem_range.mp hy)]
  rw [hsum] at h
  have hhalf : x / (N : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hN).2
    dsimp [N]
    push_cast
    linarith
  linarith

/-- Mass of a finite input whose intensities are at most `B`. -/
noncomputable def poissonSmallInputMass {k : ℕ} (pts : Fin k → ℝ)
    (w : ProbDist (Fin k)) (B : ℕ) : ℝ :=
  ∑ i, if pts i ≤ (B : ℝ) then w.pmf i else 0

theorem poissonSmallInputMass_nonneg {k : ℕ} (pts : Fin k → ℝ)
    (w : ProbDist (Fin k)) (B : ℕ) : 0 ≤ poissonSmallInputMass pts w B := by
  apply Finset.sum_nonneg
  intro i _
  split <;> first | exact w.nonneg i | exact le_rfl

theorem poissonSmallInputMass_le {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k))
    (hx : ∀ i, 0 ≤ pts i) (B : ℕ) (q : ℕ → ℝ) (hq : Summable q) :
    poissonSmallInputMass pts w B ≤
      2 * ((∑ y ∈ Finset.range (2 * B + 1), q y) +
        (∑' y : ℕ, |(mixLaw w (poissonRows pts hx)).pmf y - q y|)) := by
  classical
  let N := 2 * B + 1
  let out := mixLaw w (poissonRows pts hx)
  have hpref : poissonSmallInputMass pts w B ≤ 2 * ∑ y ∈ Finset.range N, out.pmf y := by
    unfold poissonSmallInputMass
    simp only [out, mixLaw, poissonRows, poissonLaw]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum, mul_left_comm]
    by_cases hB : pts i ≤ (B : ℝ)
    · rw [ite_eq_left hB]
      have hi : (1 : ℝ) ≤ 2 * ∑ y ∈ Finset.range N, poissonTrans 0 (pts i) y := by
        linarith [poisson_prefix_mass_ge_half (hx i) B hB]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hi (w.nonneg i)
    · rw [ite_eq_right hB]
      exact mul_nonneg (w.nonneg i) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun y _ => poisson_nonneg (hx i) y))
  have habs : Summable (fun y => |out.pmf y - q y|) := (out.hasSum.summable.sub hq).abs
  have hclose : (∑ y ∈ Finset.range N, out.pmf y) ≤
      (∑ y ∈ Finset.range N, q y) + ∑' y : ℕ, |out.pmf y - q y| := calc
    _ ≤ ∑ y ∈ Finset.range N, (q y + |out.pmf y - q y|) := by
      refine Finset.sum_le_sum fun y _ => ?_
      linarith [le_abs_self (out.pmf y - q y)]
    _ = _ + ∑ y ∈ Finset.range N, |out.pmf y - q y| := Finset.sum_add_distrib
    _ ≤ _ := add_le_add_right (habs.sum_le_tsum _ (fun y _ => abs_nonneg _)) _
  exact hpref.trans (mul_le_mul_of_nonneg_left hclose (by norm_num))

theorem dualFlat_prefix_mass_le (a N : ℕ) :
    (∑ y ∈ Finset.range N, dualFlatPmf a y) ≤ dualCellStart N / dualCellStart a := by
  simp only [dualFlatPmf, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (dualCellStart_nonneg a)
  rw [← sum_dualCellWidth N]
  refine Finset.sum_le_sum fun y _ => ?_
  unfold dualPrefix
  split <;> first | exact le_rfl | exact (dualCellWidth_pos y).le

/-- Close agreement with the square-root-flat output forces the input mass on bounded
intensities to vanish along growing square peaks. -/
theorem tendsto_poissonSmallInputMass_zero_along {k : ℕ → ℕ}
    (M : ℕ → ℕ) (hM : Tendsto M atTop atTop)
    (pts : ∀ m, Fin (k m) → ℝ) (w : ∀ m, ProbDist (Fin (k m)))
    (hx : ∀ m i, 0 ≤ pts m i)
    (hclose : Tendsto (fun m : ℕ => ∑' y : ℕ,
      |(mixLaw (w m) (poissonRows (pts m) (hx m))).pmf y - dualFlatPmf (M m ^ 2) y|)
      atTop (𝓝 0)) (B : ℕ) :
    Tendsto (fun m : ℕ => poissonSmallInputMass (pts m) (w m) B) atTop (𝓝 0) := by
  let N := 2 * B + 1
  have hprelim : Tendsto (fun m : ℕ => dualCellStart N / (2 * (m : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have ht := ((hprelim.comp hM).add hclose).const_mul (2 : ℝ)
  rw [add_zero, mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Filter.Eventually.of_forall fun m => poissonSmallInputMass_nonneg (pts m) (w m) B) ?_
  apply Filter.Eventually.of_forall
  intro m
  refine (poissonSmallInputMass_le (pts m) (w m) (hx m) B (dualFlatPmf (M m ^ 2))
    ((dualPrefix_summable _).div_const _)).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by norm_num)
  change _ ≤ dualCellStart N / (2 * (M m : ℝ))
  rw [← dualCellStart_sq (M m)]
  exact dualFlat_prefix_mass_le (M m ^ 2) N

/-- The same escape statement with an arbitrary real threshold and strict inequality. -/
theorem tendsto_poissonSmallInputMass_lt_zero_along {k : ℕ → ℕ}
    (M : ℕ → ℕ) (hM : Tendsto M atTop atTop)
    (pts : ∀ m, Fin (k m) → ℝ) (w : ∀ m, ProbDist (Fin (k m)))
    (hx : ∀ m i, 0 ≤ pts m i)
    (hclose : Tendsto (fun m : ℕ => ∑' y : ℕ,
      |(mixLaw (w m) (poissonRows (pts m) (hx m))).pmf y - dualFlatPmf (M m ^ 2) y|)
      atTop (𝓝 0)) (R : ℝ) :
    Tendsto (fun m : ℕ => ∑ i ∈ Finset.univ.filter (fun i => pts m i < R), (w m).pmf i)
      atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := exists_nat_ge R
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_poissonSmallInputMass_zero_along M hM pts w hx hclose B)
    (Filter.Eventually.of_forall fun m => Finset.sum_nonneg (fun i _ => (w m).nonneg i)) ?_
  refine Filter.Eventually.of_forall fun m => ?_
  rw [Finset.sum_filter, poissonSmallInputMass]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : pts m i < R
  · rw [ite_eq_left hi, ite_eq_left (hi.le.trans hB)]
  · rw [ite_eq_right hi]
    split <;> first | exact (w m).nonneg i | exact le_rfl

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity

import InfoTheory.Solutions.PoissonCapacityProof.DualShape
import InfoTheory.Solutions.PoissonCapacityProof.FrozenInterface
import InfoTheory.Solutions.PoissonCapacityProof.PoissonJitterEntropy

open Filter
open scoped BigOperators Topology

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

open InfoTheory.Problems.PoissonChannelDiscreteCapacity

noncomputable def dualCountLaw (a : ℕ) (b c : ℝ) (B : ℕ) (hb : 0 < b) (hc : 0 ≤ c) :
    CountableLaw where
  pmf := dualPmf a b c B
  nonneg := fun y => (dualPmf_pos a hb hc B y).le
  hasSum := dualPmf_hasSum_one a hb hc B
  firstMoment := dualPmf_firstMoment a hb hc B

noncomputable def poissonDualTailMean (x : ℝ) (a : ℕ) : ℝ :=
  ∑' y, poissonTrans 0 x y * max (dualCellStart y - dualCellStart a) 0

noncomputable def poissonDualLowMass (x : ℝ) (B : ℕ) : ℝ :=
  ∑ y ∈ Finset.range (B + 1), poissonTrans 0 x y

theorem dualCellWidth_eq_jitterWidth (y : ℕ) : dualCellWidth y = jitterWidth y := by
  simp only [dualCellWidth, dualCellStart, jitterWidth, Nat.cast_add, Nat.cast_one]

private theorem poisson_dual_tail_summable {x : ℝ} (hx : 0 ≤ x) (a : ℕ) :
    Summable (fun y => poissonTrans 0 x y * max (dualCellStart y - dualCellStart a) 0) := by
  apply ((poisson_hasSum_mean hx).summable.add (poisson_hasSum_one hx).summable).of_nonneg_of_le
  · intro y
    exact mul_nonneg (poisson_nonneg hx y) (le_max_right _ _)
  · intro y
    have hh : max (dualCellStart y - dualCellStart a) 0 ≤ (y : ℝ) + 1 := by
      refine max_le ?_ (by positivity)
      linarith [dualCellStart_le_add_one y, dualCellStart_nonneg a]
    calc
      _ ≤ poissonTrans 0 x y * ((y : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hh (poisson_nonneg hx y)
      _ = _ := by ring

theorem poissonDualTailMean_nonneg {x : ℝ} (hx : 0 ≤ x) (a : ℕ) :
    0 ≤ poissonDualTailMean x a :=
  tsum_nonneg (fun y => mul_nonneg (poisson_nonneg hx y) (le_max_right _ _))

theorem poissonDualTailMean_le_one {x : ℝ} (hx : 0 ≤ x) {a : ℕ} (ha : x ≤ (a : ℝ)) :
    poissonDualTailMean x a ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hx
  · unfold poissonDualTailMean
    have hzero (y : ℕ) :
        poissonTrans 0 0 y * max (dualCellStart y - dualCellStart a) 0 = 0 := by
      cases y with
      | zero =>
        have hz : dualCellStart 0 = 0 := by simp [dualCellStart]
        rw [hz, zero_sub, max_eq_right (neg_nonpos.mpr (dualCellStart_nonneg a)), mul_zero]
      | succ y => simp [poisson_formula]
    simp [hzero]
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hs' := Real.sq_sqrt hx.le
  have ha' : 2 * Real.sqrt x ≤ dualCellStart a := by
    unfold dualCellStart
    gcongr
  have h (y : ℕ) :
      max (dualCellStart y - dualCellStart a) 0 ≤ (((y : ℝ) - x) ^ 2 / x + 1) / 2 := by
    have ht : dualCellStart y - dualCellStart a ≤ ((y : ℝ) - x) / Real.sqrt x := by
      apply (le_div_iff₀ hs).2
      have hh := sq_nonneg (Real.sqrt (y : ℝ) - Real.sqrt x)
      have hm := mul_le_mul_of_nonneg_right ha' hs.le
      unfold dualCellStart at *
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg y : 0 ≤ (y : ℝ))]
    refine max_le (ht.trans ?_) (by positivity)
    have heq : (((y : ℝ) - x) / Real.sqrt x) ^ 2 = ((y : ℝ) - x) ^ 2 / x := by
      rw [div_pow, hs']
    nlinarith [sq_nonneg (((y : ℝ) - x) / Real.sqrt x - 1), heq]
  have hsum : HasSum (fun y : ℕ => poissonTrans 0 x y * ((((y : ℝ) - x) ^ 2 / x + 1) / 2)) 1 := by
    have hh := (((poisson_hasSum_variance hx.le).div_const x).add
      (poisson_hasSum_one hx.le)).div_const 2
    have hv (y : ℕ) :
        ((poissonTrans 0 x y * ((y : ℝ) - x) ^ 2 / x + poissonTrans 0 x y) / 2) =
          poissonTrans 0 x y * ((((y : ℝ) - x) ^ 2 / x + 1) / 2) := by ring
    simpa [hv, hx.ne'] using hh
  unfold poissonDualTailMean
  rw [← hsum.tsum_eq]
  exact (poisson_dual_tail_summable hx.le a).tsum_le_tsum
    (fun y => mul_le_mul_of_nonneg_left (h y) (poisson_nonneg hx.le y)) hsum.summable

theorem poissonDualLowMass_nonneg {x : ℝ} (hx : 0 ≤ x) (B : ℕ) :
    0 ≤ poissonDualLowMass x B := Finset.sum_nonneg (fun y _ => poisson_nonneg hx y)

theorem poissonDualLowMass_ge_half {x : ℝ} (hx : 0 ≤ x) (B : ℕ) (hB : 2 * x ≤ (B : ℝ) + 1) :
    1 / 2 ≤ poissonDualLowMass x B := by
  let p := poissonTrans 0 x
  let high : ℕ → ℝ := fun y => if B < y then p y else 0
  let low : ℕ → ℝ := fun y => if y ≤ B then p y else 0
  have hlow : Summable low := summable_of_ne_finset_zero (s := Finset.range (B+1))
    (fun y hy => by simp [low, show ¬ y ≤ B by simpa [Finset.mem_range, Nat.lt_succ_iff] using hy])
  have htlow : (∑' y, low y) = poissonDualLowMass x B := by
    rw [tsum_eq_sum (s := Finset.range (B+1)) (by
        intro y hy
        simp [low, show ¬ y ≤ B by simpa [Finset.mem_range, Nat.lt_succ_iff] using hy])]
    exact Finset.sum_congr rfl (fun y hy => by simp [low, p, Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)])
  have hpos : 0 < (B : ℝ) + 1 := by positivity
  have hp : Summable p := (poisson_hasSum_one hx).summable
  have hsum := (poisson_hasSum_mean hx).div_const ((B : ℝ) + 1)
  have hdom (y : ℕ) : high y ≤ (p y * (y : ℝ)) / ((B : ℝ) + 1) := by
    unfold high
    split
    · rename_i hy
      apply (le_div_iff₀ hpos).2
      apply mul_le_mul_of_nonneg_left _ (poisson_nonneg hx y)
      exact_mod_cast Nat.succ_le_of_lt hy
    · exact div_nonneg (mul_nonneg (poisson_nonneg hx y) (Nat.cast_nonneg y)) hpos.le
  have hhigh : Summable high := hsum.summable.of_nonneg_of_le (fun y => by
    unfold high
    split <;> simp [p, poisson_nonneg hx]) hdom
  have ht := hhigh.tsum_le_tsum hdom hsum.summable
  rw [hsum.tsum_eq] at ht
  have h₁ : (∑' y, high y) + poissonDualLowMass x B = 1 := by
    rw [← htlow, ← hhigh.tsum_add hlow]
    have hpt (y : ℕ) : high y + low y = p y := by
      by_cases hy : B < y
      · simp [high, low, hy, Nat.not_le.mpr hy]
      · simp [high, low, hy, Nat.le_of_not_gt hy]
    simp_rw [hpt]
    exact (poisson_hasSum_one hx).tsum_eq
  have h₂ : x / ((B : ℝ) + 1) ≤ 1 / 2 := (div_le_iff₀ hpos).2 (by linarith)
  linarith

private theorem dual_mul_log_algebra (p w t b c C : ℝ) (h : Prop) [Decidable h] :
    p * (w - t / b + (if h then c else 0) - C) =
      p * w - p * t / b + c * (if h then p else 0) - p * C := by
  split <;> ring

theorem poisson_dual_relative_identity {x : ℝ} (hx : 0 ≤ x) (a : ℕ) {b c : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    countableRelativeEntropy (poissonTrans 0 x) (dualPmf a b c B) =
      Real.log (dualZ a b c B) - poissonJitterEntropy x +
        poissonDualTailMean x a / b - c * poissonDualLowMass x B := by
  let p := poissonTrans 0 x
  have hp := (poisson_hasSum_one hx).summable
  let q := dualCountLaw a b c B hb hc
  let C := Real.log (dualZ a b c B)
  let w : ℕ → ℝ := fun y => p y * Real.log (jitterWidth y)
  let t : ℕ → ℝ := fun y => p y * max (dualCellStart y - dualCellStart a) 0
  let l : ℕ → ℝ := fun y => if y ≤ B then p y else 0
  have hl : Summable l := summable_of_ne_finset_zero (s := Finset.range (B+1))
    (fun y hy => by simp [l, show ¬ y ≤ B by simpa [Finset.mem_range, Nat.lt_succ_iff] using hy])
  have htl : (∑' y, l y) = poissonDualLowMass x B := by
    rw [tsum_eq_sum (s := Finset.range (B+1)) (by
        intro y hy
        simp [l, show ¬ y ≤ B by simpa [Finset.mem_range, Nat.lt_succ_iff] using hy])]
    exact Finset.sum_congr rfl (fun y hy => by simp [l, p, Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)])
  have hw : Summable w := poisson_log_jitterWidth_summable hx
  have ht : Summable t := poisson_dual_tail_summable hx a
  have hlog := dualPmf_log_summable a hb hc B p (poisson_nonneg hx)
    hp (by simpa only [mul_comm] using (poisson_hasSum_mean hx).summable)
  have h₁ (y : ℕ) : p y * Real.log (dualPmf a b c B y) =
      w y - t y / b + c * l y - p y * C := by
    rw [dualPmf_log a hb hc B y, dualCellWidth_eq_jitterWidth]
    exact dual_mul_log_algebra _ _ _ _ _ _ (y ≤ B)
  let S := ∑' y, w y
  let T := ∑' y, t y
  have hsum : HasSum (fun y => p y * Real.log (dualPmf a b c B y))
      (S - T / b + c * poissonDualLowMass x B - C) := by
    have h₀ := ((hw.hasSum.sub (ht.hasSum.div_const b)).add (hl.hasSum.mul_left c)).sub
      ((poisson_hasSum_one hx).mul_right C)
    simp only [htl, one_mul] at h₀
    change HasSum (fun y => w y - t y / b + c * l y - p y * C)
      (S - T / b + c * poissonDualLowMass x B - C) at h₀
    simpa only [h₁] using h₀
  have hH : countableEntropy (poissonLaw x hx) =
      Real.log 2 * ∑' y, negPLogP (poissonTrans 0 x y) :=
    (poisson_entropy_nats_hasSum_of_nonneg hx).tsum_eq
  change countableRelativeEntropy (poissonLaw x hx).pmf q.pmf = _
  rw [countableRelativeEntropy_eq (poissonLaw x hx) q hlog]
  change -countableEntropy (poissonLaw x hx) - (∑' y, p y * Real.log (dualPmf a b c B y)) = _
  rw [hsum.tsum_eq, hH]
  change -(Real.log 2 * ∑' y, negPLogP (p y)) -
        (S - T / b + c * poissonDualLowMass x B - C) =
      C - (Real.log 2 * (∑' y, negPLogP (p y)) + S) + T / b -
        c * poissonDualLowMass x B
  abel

/-- Uniform information radius bound from the asymptotic entropy of the root-jittered row. -/
theorem poisson_dual_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ᶠ m : ℕ in atTop,
      0 < m ∧ ∀ (x : ℝ), 0 ≤ x → x ≤ (m : ℝ) ^ 2 →
        countableRelativeEntropy (poissonTrans 0 x)
          (dualPmf (m ^ 2) (Real.sqrt (2 * (m : ℝ))) c B) ≤
            Real.log (2 * (m : ℝ)) - (Real.log (2 * Real.pi) + 1) / 2 + ε := by
  let hG := (Real.log (2 * Real.pi) + 1) / 2
  let δ := ε / 3
  have hδ : 0 < δ := by unfold δ; positivity
  have hT' : ∀ᶠ x in atTop, hG - δ < poissonJitterEntropy x :=
    poisson_jitter_entropy_tendsto.eventually (lt_mem_nhds (sub_lt_self hG hδ))
  obtain ⟨T, hT⟩ := eventually_atTop.1 hT'
  let U := max T 0
  let B := ⌈2 * U⌉₊
  let c := 2 * max (hG + U / 2) 0
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (le_max_right _ _)
  have hB : 2 * U ≤ (B : ℝ) := Nat.le_ceil _
  have habsorb (x : ℝ) (hx : 0 ≤ x) :
      hG - δ ≤ poissonJitterEntropy x + c * poissonDualLowMass x B := by
    by_cases hTx : T ≤ x
    · linarith [hT x hTx, mul_nonneg hc (poissonDualLowMass_nonneg hx B)]
    · have hxU : x ≤ U := (le_of_lt (lt_of_not_ge hTx)).trans (le_max_left _ _)
      have hbB : 2 * x ≤ (B : ℝ) + 1 := by linarith
      have hm := mul_le_mul_of_nonneg_left (poissonDualLowMass_ge_half hx B hbB) hc
      have hmax : hG + U / 2 ≤ max (hG + U / 2) 0 := le_max_left _ _
      unfold c at hm
      linarith [poisson_jitter_entropy_lower hx]
  let L : ℕ → ℝ := fun m => 2 * (m : ℝ)
  let b : ℕ → ℝ := fun m => Real.sqrt (L m)
  let Z : ℕ → ℝ := fun m => dualZ (m ^ 2) (b m) c B
  have hL : Tendsto L atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hb : Tendsto b atTop atTop := Real.tendsto_sqrt_atTop.comp hL
  have hb' : Tendsto (fun m => 1 / b m) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hb
  have hratio : Tendsto (fun m => Z m / L m) atTop (𝓝 1) := tendsto_dualZ_normalized hc B
  have hlog : Tendsto (fun m => Real.log (Z m / L m)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
  refine ⟨B, c, hc, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hb'.eventually (gt_mem_nhds hδ),
    hlog.eventually (gt_mem_nhds hδ)] with m hm hbδ hlδ
  refine ⟨hm, fun x hx hxm => ?_⟩
  have hLm : 0 < L m := by unfold L; positivity
  have hbm : 0 < b m := Real.sqrt_pos.2 hLm
  have hZm : 0 < Z m := dualZ_pos (m ^ 2) hbm hc B
  change Real.log (Z m / L m) < δ at hlδ
  rw [Real.log_div hZm.ne' hLm.ne'] at hlδ
  change 1 / b m < δ at hbδ
  change countableRelativeEntropy (poissonTrans 0 x) (dualPmf (m ^ 2) (b m) c B) ≤
    Real.log (L m) - hG + ε
  have htail := div_le_div_of_nonneg_right
    (poissonDualTailMean_le_one hx (show x ≤ ((m ^ 2 : ℕ) : ℝ) by exact_mod_cast hxm)) hbm.le
  rw [poisson_dual_relative_identity hx (m ^ 2) hbm hc B]
  change Real.log (Z m) - poissonJitterEntropy x + poissonDualTailMean x (m ^ 2) / b m -
    c * poissonDualLowMass x B ≤ _
  linarith [habsorb x hx, show 3 * δ = ε by unfold δ; ring]

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity

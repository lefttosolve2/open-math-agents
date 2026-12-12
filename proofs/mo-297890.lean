import OMAStatements.S_mo_297890
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_297890 Filter Set Topology
open scoped ENNReal
namespace MovingObstacle

variable {T : ℝ} {x : Trajectory T} {u : ℕ → Trajectory T}
  {hT : 0 < T} {y : ℝ} {e : ℕ → ℝ}

-- Each fixed grid only sees finitely many point evaluations.
lemma energyBound (hu : ∀ t, Tendsto (fun j => u j t) atTop (𝓝 (x t))) :
    energy x ≤ liminf (fun j => cost hT y (e j) (u j)) atTop := by
  apply iSup_le
  intro p
  have hp : Tendsto (fun j => sampleEnergy p (u j)) atTop (𝓝 (sampleEnergy p x)) := by
    apply tendsto_finsetSum
    intro i _
    exact (((hu (p.time i.succ)).sub (hu (p.time i.castSucc))).pow 2).div_const _
  refine (ENNReal.tendsto_ofReal hp).liminf_eq.ge.trans (liminf_le_liminf ?_)
  apply Eventually.of_forall
  intro j
  simp only [cost]
  split
  · exact le_iSup (fun q => ENNReal.ofReal (sampleEnergy q (u j))) p
  · exact le_top

lemma eventuallyOutside (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ t, Tendsto (fun j => u j t) atTop (𝓝 (x t)))
    (h : ¬ feasible hT y 0 x) : ∀ᶠ j in atTop, ¬ feasible hT y (e j) (u j) := by
  let a : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  let b : Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
  by_cases ha : x a = 0
  · by_cases hb : x b = y
    · have neg : ¬ ∀ t, 0 ≤ x t := fun ht => h ⟨ha, hb, ht⟩
      obtain ⟨t, ht⟩ := not_forall.mp neg
      filter_upwards [(hu t).eventually_lt he (lt_of_not_ge ht)] with j hj
      exact fun hf => hj.not_ge (hf.2.2 t)
    · filter_upwards [(hu b).eventually_ne hb] with j hj
      exact fun hf => hj hf.2.1
  · have hne := ((hu a).sub he).eventually_ne (sub_ne_zero.mpr ha)
    filter_upwards [hne] with j hj
    exact fun hf => hj (sub_eq_zero.mpr hf.1)

lemma lower (he : Tendsto e atTop (𝓝 0))
    (hu : ∀ t, Tendsto (fun j => u j t) atTop (𝓝 (x t))) :
    cost hT y 0 x ≤ liminf (fun j => cost hT y (e j) (u j)) atTop := by
  by_cases h : feasible hT y 0 x
  · rw [cost, if_pos h]
    exact energyBound hu
  refine le_liminf_of_le (h := ?_)
  filter_upwards [eventuallyOutside he hu h] with j hj
  simp only [cost, if_neg hj, le_top]

-- Affine interpolation toward the fixed terminal value.
noncomputable def adjust (y ε : ℝ) (x : Trajectory T) : Trajectory T :=
  ε • (1 : Trajectory T) + (1 - ε/y) • x

lemma adjustAt (y ε : ℝ) (x : Trajectory T) (t : Icc (0 : ℝ) T) :
    adjust y ε x t = ε + (1 - ε/y) * x t := by
  simp [adjust]

lemma adjustLimit (he : Tendsto e atTop (𝓝 0)) (y : ℝ) (x : Trajectory T) :
    Tendsto (fun j => adjust y (e j) x) atTop (𝓝 x) := by
  have hc : Tendsto (fun j => 1 - e j / y) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (he.div_const y)
  have h := (he.smul (tendsto_const_nhds (x := (1 : Trajectory T)))).add
    (hc.smul (tendsto_const_nhds (x := x)))
  simpa only [adjust, zero_smul, one_smul, zero_add] using h

lemma adjustFeasible (h : feasible hT y 0 x) (hy : 0 < y) {ε : ℝ} (he : ε ≤ y) :
    feasible hT y ε (adjust y ε x) := by
  refine ⟨?_, ?_, fun t => ?_⟩
  · rw [adjustAt, h.1, mul_zero, add_zero]
  · rw [adjustAt, h.2.1, sub_mul, one_mul, div_mul_cancel₀ _ hy.ne']
    ring
  · rw [adjustAt]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr
      ((div_le_one hy).mpr he)) (h.2.2 t))

lemma adjustEnergy (hy : 0 < y) {ε : ℝ} (he : 0 ≤ ε) (hle : ε ≤ y)
    (x : Trajectory T) : energy (adjust y ε x) ≤ energy x := by
  have hc : (1 - ε / y)^2 ≤ 1 := by
    have h₀ := div_nonneg he hy.le
    have h₁ := (div_le_one hy).mpr hle
    nlinarith
  apply iSup_le
  intro p
  refine le_trans ?_ (le_iSup (fun q => ENNReal.ofReal (sampleEnergy q x)) p)
  apply ENNReal.ofReal_le_ofReal
  apply Finset.sum_le_sum
  intro i _
  have hp : (p.time i.castSucc).val < (p.time i.succ).val :=
    p.ordered Fin.castSucc_lt_succ
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) (sub_nonneg.mpr hp.le))
  rw [adjustAt, adjustAt, add_sub_add_left_eq_sub, ← mul_sub, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) hc

lemma recovery (he : Tendsto e atTop (𝓝 0)) (hp : ∀ j, 0 < e j) (hy : y ≠ 0)
    (x : Trajectory T) : ∃ u : ℕ → Trajectory T, Tendsto u atTop (𝓝 x) ∧
      limsup (fun j => cost hT y (e j) (u j)) atTop ≤ cost hT y 0 x := by
  by_cases h : feasible hT y 0 x
  · have hpos : 0 < y := lt_of_le_of_ne
      (h.2.1 ▸ h.2.2 ⟨T, hT.le, le_rfl⟩) (Ne.symm hy)
    refine ⟨fun j => adjust y (e j) x, adjustLimit he _ _, ?_⟩
    refine limsup_le_of_le (h := ?_)
    filter_upwards [he.eventually (gt_mem_nhds hpos)] with j hj
    rw [cost, if_pos (adjustFeasible h hpos hj.le), cost, if_pos h]
    exact adjustEnergy hpos (hp j).le hj.le x
  · refine ⟨fun _ => x, tendsto_const_nhds, ?_⟩
    rw [show cost hT y 0 x = ∞ from if_neg h]
    exact le_top

lemma obstruction (hp : ∀ j, 0 < e j) : ¬ GammaLimit hT 0 e := by
  intro h
  obtain ⟨u, _, hu⟩ := (h 0).2
  have hbad (j : ℕ) : cost hT 0 (e j) (u j) = ∞ := by
    apply if_neg
    intro hj
    exact (hp j).not_ge ((hj.2.2 _).trans_eq hj.2.1)
  have hzero : cost hT 0 0 0 = 0 := by
    have hz : feasible hT 0 0 0 := by simp [feasible]
    simp [cost, hz, energy, sampleEnergy]
  simp only [hbad, limsup_const, hzero] at hu
  exact ENNReal.zero_ne_top (le_zero_iff.mp hu).symm

end MovingObstacle

theorem OMA.solution : type_of% @OMA.S_mo_297890.main := by
  intro T hT y e hp he
  constructor
  · intro h hy
    subst y
    exact MovingObstacle.obstruction hp h
  · intro hy x
    refine ⟨?_, MovingObstacle.recovery he hp hy x⟩
    intro u hu
    apply MovingObstacle.lower he
    intro t
    exact ((continuous_eval_const t :
      Continuous (fun z : Trajectory T => z t)).tendsto x).comp hu


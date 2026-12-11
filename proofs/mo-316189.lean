import OMAStatements.S_mo_316189

/-!
# The rate-n transition operator and the return to deterministic time

The first part is an identity in a real Banach algebra. For the second,
use the strong law for arrival times, then compare to the same continuous
test path on [0,T+1] at the arrival of step floor(n t) and at time t.
In the Markov interpretation, conditioning the integrated identity on the
full state gives the Dynkin identity for f composed with the projection.
The integrand uses the full state. Only the limiting generator must close
on functions of the observed coordinate. No projected Markov property is used.
-/

open Filter Set MeasureTheory ProbabilityTheory NormedSpace OMA.S_mo_316189
open scoped Topology BoundedContinuousFunction

namespace Poissonization316189

section Operators

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Factor the transition exponential for a discrete step operator under a Poisson clock. -/
theorem transition_exp (P : A) (r t : ℝ) :
    exp (t • (r • (P - 1))) = Real.exp (-(r * t)) • exp ((r * t) • P) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hsplit : t • (r • (P - 1)) = algebraMap ℝ A (-(r * t)) + (r * t) • P := by
    rw [smul_smul, mul_comm t r, smul_sub, Algebra.algebraMap_eq_smul_one,
      neg_smul, sub_eq_add_neg, add_comm]
  rw [hsplit, exp_add_of_commute (Algebra.commute_algebraMap_left _ _),
    ← algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, ← Algebra.smul_def]

/-- At time zero the generator is the clock rate times the one-step increment. -/
theorem hasDerivAt_transition_zero (P : A) (r : ℝ) :
    HasDerivAt (fun t : ℝ => exp (t • (r • (P - 1)))) (r • (P - 1)) 0 := by
  simpa only [zero_smul, exp_zero, one_mul] using
    hasDerivAt_exp_smul_const (r • (P - 1)) (0 : ℝ)

theorem poisson_sum (P : A) (r t : ℝ) :
    HasSum (fun k : ℕ => (Real.exp (-(r*t)) * ((r*t)^k / (k.factorial : ℝ))) • P^k)
      (exp (t • (r • (P - 1)))) := by
  rw [transition_exp]
  have h := (exp_series_hasSum_exp' (𝕂 := ℝ) ((r*t) • P)).const_smul (Real.exp (-(r*t)))
  simpa only [smul_pow, smul_smul, div_eq_inv_mul] using h

theorem dynkin (G : A) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, exp (s • G) * G) = exp (t • G) - 1 := by
  simpa only [zero_smul, exp_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => exp (s • G)) (a := (0:ℝ)) (b := t)
      (fun s _ => hasDerivAt_exp_smul_const G s)
      ((show Continuous (fun s : ℝ => exp (s • G) * G) from
        ((continuous_iff_continuousAt.2 fun s => (hasDerivAt_exp_smul_const G s).continuousAt).mul
          continuous_const)).intervalIntegrable _ _)

omit [CompleteSpace A] in
theorem transition_zero (G : A) : transition G 0 = 1 := by
  simp only [transition, zero_smul, exp_zero]

theorem semigroup (G : A) (u v : ℝ) :
    transition G (u+v) = transition G u * transition G v := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  unfold transition
  rw [add_smul, exp_add_of_commute (((Commute.refl G).smul_left u).smul_right v)]

end Operators

/-- The uniform arrival-time estimate on one trajectory, including the first few arrivals. -/
theorem grid_bound (s : ℕ → ℝ) (h0 : s 0 = 0) (hm : StrictMono s)
    (hs : Tendsto (fun k : ℕ => s k / (k : ℝ)) atTop (𝓝 1))
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ n*T → |s k / n - (k : ℝ) / n| < d := by
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 hs (d / T) (by positivity)).and (eventually_gt_atTop 0))
  have hlarge : ∀ᶠ n : ℕ in atTop, (s K + (K : ℝ)) / d < n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hlarge, eventually_gt_atTop 0] with n hn hn0 k hk
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  rw [← sub_div, abs_div, abs_of_pos hn', div_lt_iff₀ hn']
  by_cases hkK : K ≤ k
  · obtain ⟨h, hkp⟩ := hK k hkK
    have hkp' : 0 < (k : ℝ) := by exact_mod_cast hkp
    rw [Real.dist_eq, div_sub_one hkp'.ne', abs_div, abs_of_pos hkp', div_lt_iff₀ hkp'] at h
    refine lt_of_lt_of_le h ?_
    calc
      _ ≤ d / T * (n * T) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = d * n := by field_simp
  · have hsmall := hm.monotone (le_of_not_ge hkK)
    have hh : 0 ≤ s k := h0 ▸ hm.monotone (Nat.zero_le k)
    have hkn : (k : ℝ) ≤ K := by exact_mod_cast (le_of_not_ge hkK)
    have hnK := (div_lt_iff₀ hd).1 hn
    rw [abs_lt]
    constructor <;> linarith

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {μ : Measure Ω} {ν : Measure W} [IsProbabilityMeasure μ]

/-- Nonnegative arrival times of a unit-rate Poisson clock satisfy these conditions a.s. -/
def ClockPath (s : ℕ → ℝ) (N : ℝ → ℕ) : Prop :=
  s 0 = 0 ∧ StrictMono s ∧ Tendsto (fun k : ℕ => s k / (k : ℝ)) atTop (𝓝 1) ∧
    ∀ t ≥ 0, ∀ k : ℕ, N t = k ↔ s k ≤ t ∧ t < s (k+1)

def BadGrid (s : Ω → ℕ → ℝ) (T d : ℝ) (n : ℕ) : Set Ω :=
  {ω | ¬ ∀ k : ℕ, (k : ℝ) ≤ n*T → |s ω k / n - (k : ℝ) / n| < d}

theorem grid_probability {s : Ω → ℕ → ℝ} {N : Ω → ℝ → ℕ}
    (hmeas : ∀ k, Measurable fun ω => s ω k)
    (hclock : ∀ᵐ ω ∂μ, ClockPath (s ω) (N ω))
    {T d ε : ℝ} (hT : 0 < T) (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ n in atTop, μ.real (BadGrid s T d n) < ε := by
  have hmb : ∀ n, MeasurableSet (BadGrid s T d n) := by
    intro n
    have good : MeasurableSet {ω | ∀ k : ℕ, (k : ℝ) ≤ n*T →
        |s ω k / n - (k : ℝ) / n| < d} := by
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun k => ?_
      by_cases hk : (k : ℝ) ≤ n*T
      · simp only [hk, true_implies]
        exact measurableSet_lt (((hmeas k).div_const n).sub_const _).abs measurable_const
      · simp [hk]
    exact good.compl
  have hh : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ BadGrid s T d n ↔ ω ∈ (∅ : Set Ω) := by
    filter_upwards [hclock] with ω hω
    filter_upwards [grid_bound (s ω) hω.1 hω.2.1 hω.2.2.1 hT hd] with n hn
    exact iff_of_false (fun h => h hn) (notMem_empty _)
  have hp := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    MeasurableSet.empty hmb hh
  have hpr : Tendsto (fun n => μ.real (BadGrid s T d n)) atTop (𝓝 0) := by
    simpa only [measure_empty, ENNReal.toReal_zero, Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μ ∅)).comp hp
  exact hpr.eventually (gt_mem_nhds he)

/-- Evaluate the Poissonized path at its kth arrival. No assumption on the projected chain. -/
theorem tube_transfer {s : ℕ → ℝ} {N : ℝ → ℕ} (hc : ClockPath s N)
    {n : ℕ} (hn : 0 < (n : ℝ)) {T d a : ℝ} (hd1 : d ≤ 1)
    (hnlarge : 1 / (n : ℝ) < d)
    (hg : ∀ k : ℕ, (k : ℝ) ≤ n*T → |s k / n - (k : ℝ) / n| < d)
    {K : Set (ℝ → ℝ)}
    (hm : ∀ f ∈ K, ∀ u ∈ Icc (0 : ℝ) (T+1), ∀ v ∈ Icc (0 : ℝ) (T+1),
      |u-v| < d+d → |f u-f v| < a/2)
    (x : ℕ → ℝ) (hy : InTube (fun u => x (N (n*u))) K (T+1) (a/2)) :
    InTube (fun t => x ⌊(n : ℝ)*t⌋₊) K T a := by
  obtain ⟨f,hf,hnear⟩ := hy
  refine ⟨f,hf,?_⟩
  intro t ht
  let k := ⌊(n : ℝ)*t⌋₊
  have hk : (k : ℝ) ≤ n*t := Nat.floor_le (mul_nonneg hn.le ht.1)
  have hkt : (k : ℝ)/n ≤ t := (div_le_iff₀ hn).2 (by rwa [mul_comm])
  have hv : t < (k : ℝ)/n + 1/n := by
    rw [← add_div, lt_div_iff₀ hn, mul_comm]
    exact Nat.lt_floor_add_one _
  have hgk := abs_lt.1 (hg k (hk.trans (mul_le_mul_of_nonneg_left ht.2 hn.le)))
  have hs0 : 0 ≤ s k := hc.1 ▸ hc.2.1.monotone (Nat.zero_le k)
  have hu : s k / n ∈ Icc (0 : ℝ) (T+1) :=
    ⟨div_nonneg hs0 hn.le, by linarith [ht.2]⟩
  have hit : N (n * (s k / n)) = k := by
    rw [mul_div_cancel₀ _ hn.ne']
    exact (hc.2.2.2 _ hs0 k).2 ⟨le_rfl, hc.2.1 (Nat.lt_succ_self k)⟩
  have hx := hnear _ hu
  dsimp only at hx
  rw [hit] at hx
  have hfm := hm f hf _ hu t ⟨ht.1, by linarith [ht.2]⟩
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  change |x k - f t| ≤ a
  linarith [abs_sub_le (x k) (f (s k / n)) (f t)]

/-- Weak convergence of projected Poissonized paths implies the same limit at fixed steps. -/
theorem transfer {s : Ω → ℕ → ℝ} {N : Ω → ℝ → ℕ}
    (hmeas : ∀ k, Measurable fun ω => s ω k)
    (hclock : ∀ᵐ ω ∂μ, ClockPath (s ω) (N ω))
    (X : ℕ → Ω → ℕ → ℝ) (U : W → ℝ → ℝ)
    (hy : WeakToContinuous μ ν (fun n ω t => X n ω (N ω (n*t))) U) :
    WeakToContinuous μ ν (fun n ω t => X n ω ⌊(n : ℝ)*t⌋₊) U := by
  intro K hK T hT a ha ε he
  obtain ⟨b,hb,hf⟩ := hK (T+1) (by linarith) (a/2) (by positivity)
  let d := min (b/2) 1
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdb : d + d ≤ b := by linarith [show d ≤ b/2 from min_le_left _ _]
  have hn : ∀ᶠ n : ℕ in atTop, 1/d < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hn, eventually_gt_atTop 0,
    grid_probability hmeas hclock hT hd (half_pos he),
    hy K hK (T+1) (by linarith) (a/2) (half_pos ha) (ε/2) (half_pos he)]
    with n hn1 hn0 hbad hprob
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hnlarge : 1 / (n : ℝ) < d := by
    rw [div_lt_iff₀ hn', mul_comm]
    exact (div_lt_iff₀ hd).1 hn1
  let B := {ω | ¬ InTube (fun u => X n ω (N ω ((n : ℝ)*u))) K (T+1) (a/2)}
  let D := {ω | ¬ InTube (fun t => X n ω ⌊(n : ℝ)*t⌋₊) K T a}
  have hinc : D ≤ᵐ[μ] (B ∪ BadGrid s T d n : Set Ω) := by
    filter_upwards [hclock] with ω hω
    intro hD
    by_cases hg : ω ∈ BadGrid s T d n
    · exact Or.inr hg
    refine Or.inl fun hY => hD ?_
    exact tube_transfer hω hn' hd1 hnlarge (not_not.mp hg)
      (fun f hfK u hu v hv huv => hf f hfK u hu v hv (huv.trans_le hdb)) (X n ω) hY
  calc
    μ.real D ≤ μ.real (B ∪ BadGrid s T d n) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hinc)
    _ ≤ μ.real B + μ.real (BadGrid s T d n) := measureReal_union_le _ _
    _ ≤ ν.real {w | U w ∉ K} + ε := by
      change μ.real B ≤ _ at hprob
      linarith

omit [IsProbabilityMeasure μ] in
theorem arrival_law {H : ℕ → Ω → ℝ} {N : Ω → ℝ → ℕ} (hc : UnitClock μ H N) :
    ∀ᵐ ω ∂μ, ClockPath (fun k => ∑ i ∈ Finset.range k, H i ω) (N ω) := by
  obtain ⟨_, hi, hl, hmean, hpaths⟩ := hc
  have hint : Integrable (H 0) μ := by
    by_contra h
    rw [integral_undef h] at hmean
    exact zero_ne_one hmean
  have hlln := strong_law_ae_real H hint (fun _ _ hij => hi.indepFun hij)
    (fun i => (hl i).identDistrib (hl 0))
  rw [hmean] at hlln
  filter_upwards [hpaths, hlln] with ω hω hlim
  exact ⟨by simp, hω.1, hlim, hω.2⟩

end Poissonization316189

open Poissonization316189

theorem OMA.solution : type_of% @OMA.S_mo_316189.main := by
  constructor
  · intro E _ n _ P _ _
    refine ⟨fun t _ => poisson_sum P n t, transition_zero _,
      fun u v _ _ => semigroup _ u v, hasDerivAt_transition_zero P n, ?_⟩
    intro π f x
    constructor
    · rfl
    · intro t _
      exact congrArg (fun A : (E →ᵇ ℝ) →L[ℝ] (E →ᵇ ℝ) => A (f.compContinuous π) x)
        (dynkin ((n : ℝ) • (P - 1)) t)
  · intro Ω W _ _ μ ν _ _ H N hc X U _ _ _ _ hy
    exact transfer (fun k => Finset.measurable_fun_sum _ (fun i _ => hc.1 i))
      (arrival_law hc) X U hy

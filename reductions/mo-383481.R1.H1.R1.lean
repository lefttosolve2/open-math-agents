import OMAReductions.R_mo_383481_R1

/-!
Separate the arithmetic of the empirical power moments at dyadic cutoffs
from the drift between cutoffs. Compactness and polynomial approximation
then turn convergence of the moments into a weak limit.

Credit: @para1lel. The empirical normalization follows the parent reduction
by @perturbedmuffin, PR #141011.
-/

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal

namespace OMA.R_mo_383481_R1_H1_R1

private abbrev Interval := Set.Icc (0 : ℝ) 1

private noncomputable def exponent (p : ℕ) : ℝ :=
  if p = 2 then 1 else Real.log (orderOf (2 : ZMod p) : ℝ) / Real.log p

private noncomputable def moment (r x : ℕ) : ℝ :=
  (∑ p ∈ (max x 2).primesLE, exponent p ^ r) / ((max x 2).primeCounting : ℝ)

/-- Each empirical power moment converges along dyadic cutoffs. -/
def H1 : Prop :=
  let e (p : ℕ) : ℝ := if p = 2 then 1 else Real.log (orderOf (2 : ZMod p) : ℝ) / Real.log p
  let m (r x : ℕ) := (∑ p ∈ (max x 2).primesLE, e p ^ r) / ((max x 2).primeCounting : ℝ)
  ∀ r : ℕ, ∃ c : ℝ, Tendsto (fun n : ℕ => m r (2 ^ n)) atTop (𝓝 c)

/-- The power moments vary by a uniformly vanishing amount within each dyadic block. -/
def H2 : Prop :=
  let e (p : ℕ) : ℝ := if p = 2 then 1 else Real.log (orderOf (2 : ZMod p) : ℝ) / Real.log p
  let m (r x : ℕ) := (∑ p ∈ (max x 2).primesLE, e p ^ r) / ((max x 2).primeCounting : ℝ)
  ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ x : ℕ, 2 ^ n ≤ x → x < 2 ^ (n + 1) → |m r x - m r (2 ^ n)| < ε

section

private theorem all_cutoffs (dyadic : H1) (drift : H2) (r : ℕ) :
    ∃ c : ℝ, Tendsto (moment r) atTop (𝓝 c) := by
  obtain ⟨c, hc⟩ := dyadic r
  change Tendsto (fun n : ℕ => moment r (2 ^ n)) atTop (𝓝 c) at hc
  change ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ x : ℕ, 2 ^ n ≤ x → x < 2 ^ (n + 1) → |moment r x - moment r (2 ^ n)| < ε at drift
  refine ⟨c, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hc (ε / 2) (half_pos hε)).and (drift r (ε / 2) (half_pos hε)))
  filter_upwards [eventually_ge_atTop (2 ^ N : ℕ)] with x hx
  have hx₀ : x ≠ 0 := (lt_of_lt_of_le (by positivity) hx).ne'
  have hn : N ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hx
  obtain ⟨hclose, hblock⟩ := hN (Nat.log 2 x) hn
  have hdiff := hblock x (Nat.pow_log_le_self 2 hx₀) (Nat.lt_pow_succ_log_self (by decide) x)
  rw [Real.dist_eq] at hclose ⊢
  calc
    |moment r x - c| ≤ |moment r x - moment r (2 ^ Nat.log 2 x)| +
        |moment r (2 ^ Nat.log 2 x) - c| := by
      have heq : moment r x - c = (moment r x - moment r (2 ^ Nat.log 2 x)) +
          (moment r (2 ^ Nat.log 2 x) - c) := by ring
      conv_lhs => rw [heq]
      exact abs_add_le _ _
    _ < ε := by linarith

private theorem exponent_mem {p : ℕ} (hp : p.Prime) : exponent p ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases he : p = 2
  · simp [exponent, he]
  have hp₂ : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm he)
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hpd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact (not_le_of_gt hp₂) (Nat.le_of_dvd (by decide) hpd)
  have hpow := ZMod.pow_card_sub_one_eq_one htwo
  have hpos : 0 < p - 1 := by omega
  have ho : 0 < orderOf (2 : ZMod p) :=
    Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hpow) hpos
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  constructor
  · rw [exponent, if_neg he]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast ho)) (Real.log_pos hp').le
  · change (if p = 2 then 1 else Real.log (orderOf (2 : ZMod p) : ℝ) / Real.log p) ≤ 1
    apply (OMA.R_mo_383481_R1.order_le_iff_exponent_le hp hp₂ 1).mpr
    rw [Real.rpow_one]
    exact_mod_cast (orderOf_le_of_pow_eq_one hpos hpow).trans (Nat.sub_le p 1)

private noncomputable def point (p : ℕ) : Interval :=
  if hp : p.Prime then ⟨exponent p, exponent_mem hp⟩ else ⟨0, by simp⟩

private theorem point_coe {p : ℕ} (hp : p.Prime) : (point p : ℝ) = exponent p := by
  simp [point, hp]

private noncomputable def empirical (x : ℕ) : ProbabilityMeasure Interval := by
  let ν : Measure Interval := ((max x 2).primeCounting : ℝ≥0∞)⁻¹ •
    ∑ p ∈ (max x 2).primesLE, Measure.dirac (point p)
  have hmem : 2 ∈ (max x 2).primesLE := Nat.mem_primesLE.mpr ⟨le_max_right _ _, Nat.prime_two⟩
  have hpos : 0 < (max x 2).primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_pos.mpr ⟨2, hmem⟩
  refine ⟨ν, ⟨?_⟩⟩
  simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), sum_const, nsmul_eq_mul,
    mul_one, Nat.primesLE_card_eq_primeCounting]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)

private theorem empirical_integral (x : ℕ) (f : C(Interval, ℝ)) :
    (∫ a, f a ∂(empirical x : Measure Interval)) =
      (∑ p ∈ (max x 2).primesLE, f (point p)) / ((max x 2).primeCounting : ℝ) := by
  change (∫ a, f a ∂(((max x 2).primeCounting : ℝ≥0∞)⁻¹ •
      ∑ p ∈ (max x 2).primesLE, Measure.dirac (point p))) = _
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp [integral_dirac, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  · intro p hp
    exact integrable_dirac (by simp)

private def powerTest (r : ℕ) : C(Interval, ℝ) :=
  ⟨fun a => (a : ℝ) ^ r, continuous_subtype_val.pow r⟩

private theorem empirical_moment (r x : ℕ) :
    (∫ a, powerTest r a ∂(empirical x : Measure Interval)) = moment r x := by
  rw [empirical_integral, moment]
  congr 1
  exact Finset.sum_congr rfl fun p hp => by
    change (point p : ℝ) ^ r = _
    rw [point_coe (Nat.mem_primesLE.mp hp).2]

private theorem continuous_test_integral (μ : ProbabilityMeasure Interval) :
    Continuous (fun f : C(Interval, ℝ) => ∫ a, f a ∂(μ : Measure Interval)) := by
  apply ((lipschitzWith_iff_dist_le_mul (K := 1)).mpr ?_).continuous
  intro f g
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [← integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simpa using (norm_integral_le_of_norm_le_const (μ := (μ : Measure Interval))
    (ae_of_all _ fun a => (f - g).norm_coe_le_norm a))

private theorem law_unique (μ ν : ProbabilityMeasure Interval)
    (hm : ∀ r : ℕ, (∫ a, powerTest r a ∂(μ : Measure Interval)) =
      ∫ a, powerTest r a ∂(ν : Measure Interval)) : μ = ν := by
  have closed : IsClosed {f : C(Interval, ℝ) |
      (∫ a, f a ∂(μ : Measure Interval)) = ∫ a, f a ∂(ν : Measure Interval)} :=
    isClosed_eq (continuous_test_integral μ) (continuous_test_integral ν)
  have hpoly : (polynomialFunctions (Set.Icc (0 : ℝ) 1) : Set C(Interval, ℝ)) ⊆
      {f : C(Interval, ℝ) | (∫ a, f a ∂(μ : Measure Interval)) =
        ∫ a, f a ∂(ν : Measure Interval)} := by
    rintro f ⟨p, _, rfl⟩
    change (∫ a : Interval, p.eval (a : ℝ) ∂(μ : Measure Interval)) =
      ∫ a : Interval, p.eval (a : ℝ) ∂(ν : Measure Interval)
    simp only [Polynomial.eval_eq_sum, Polynomial.sum]
    rw [integral_finsetSum, integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [integral_const_mul, integral_const_mul]
      exact congrArg (p.coeff i * ·) (hm i)
    all_goals
      intro i hi
      exact (continuous_const.mul (continuous_subtype_val.pow i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hall := closure_minimal hpoly closed
  have htop : closure (polynomialFunctions (Set.Icc (0 : ℝ) 1) : Set C(Interval, ℝ)) = Set.univ := by
    change ((polynomialFunctions (Set.Icc (0 : ℝ) 1)).topologicalClosure : Set C(Interval, ℝ)) = Set.univ
    rw [polynomialFunctions.topologicalClosure]
    rfl
  rw [htop] at hall
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact hall (mem_univ f.toContinuousMap)

theorem main : H1 → H2 → OMA.R_mo_383481_R1.H1 := by
  intro dyadic drift
  choose c hc using all_cutoffs dyadic drift
  obtain ⟨μ, _, hμ⟩ := isCompact_univ.exists_mapClusterPt
    (f := (atTop : Filter ℕ)) (u := empirical) (by simp)
  have value (ν : ProbabilityMeasure Interval) (hν : MapClusterPt ν atTop empirical) (r : ℕ) :
      (∫ a, powerTest r a ∂(ν : Measure Interval)) = c r := by
    let L := 𝓝 ν ⊓ Filter.map empirical atTop
    have : L.NeBot := hν
    let I := fun ρ : ProbabilityMeasure Interval => ∫ a, powerTest r a ∂(ρ : Measure Interval)
    have hI : Continuous I := ProbabilityMeasure.continuous_integral_continuousMap (powerTest r)
    apply tendsto_nhds_unique (hI.continuousAt.tendsto.mono_left (show L ≤ 𝓝 ν from inf_le_left))
    apply Tendsto.mono_left _ (show L ≤ Filter.map empirical atTop from inf_le_right)
    rw [tendsto_map'_iff]
    simp only [I, Function.comp_def, empirical_moment]
    exact hc r
  have hlim : Tendsto empirical atTop (𝓝 μ) := by
    apply tendsto_nhds_of_unique_mapClusterPt
    intro ν hν
    exact law_unique ν μ fun r => (value ν hν r).trans (value μ hμ r).symm
  let incl : Interval → ℝ := Subtype.val
  have hcIncl : Continuous incl := continuous_subtype_val
  let ν := μ.map hcIncl.measurable.aemeasurable
  refine ⟨ν, fun f => ?_⟩
  let g : C(Interval, ℝ) := ⟨f ∘ incl, f.continuous.comp hcIncl⟩
  have hg := (ProbabilityMeasure.continuous_integral_continuousMap g).continuousAt.tendsto.comp hlim
  have htarget : (∫ a, f a ∂(ν : Measure ℝ)) = ∫ a, g a ∂(μ : Measure Interval) := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map hcIncl.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  rw [htarget]
  refine hg.congr fun x => ?_
  rw [Function.comp_apply, empirical_integral]
  congr 1
  exact Finset.sum_congr rfl fun p hp => by
    change f (point p : ℝ) = _
    rw [point_coe (Nat.mem_primesLE.mp hp).2]
    rfl

end

end OMA.R_mo_383481_R1_H1_R1

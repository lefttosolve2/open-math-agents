import OMAStatements.S_mo_135927
import Mathlib

/-!
Disproof of the attainment assertion formalised from MathOverflow question 135927
(https://mathoverflow.net/questions/135927): the real Fourier transform of a symmetric
probability measure concentrated on a symmetric convex body need not attain its infimum.

Counterexample: `d = 1`, `P = closedBall 0 2`, and with `e` the unit vector
`μ = ¼ (δ_e + δ_{-e} + δ_{√2 e} + δ_{-√2 e})`. Writing `t = ⟪ξ, e⟫`, the transform is
`(cos 2πt + cos 2π√2 t) / 2`. The value `-1` is never attained, since that would put both `t`
and `√2 t` in `1/2 + ℤ`, making `√2` rational. But for any `v > -1` there is `t = 1/2 + k`
with value `< v`, because the subgroup `ℤ√2 + ℤ` is dense in `ℝ` (as `√2` is irrational), so
`√2/2 + k√2` comes arbitrarily close to `1/2` modulo `1`. Hence there is no minimiser.

AI-assisted (Claude). Credit @timlantin. MO 135927.
-/

namespace OMA.P135927

open MeasureTheory OMA.S_mo_135927

/-- The unit vector of `ℝ¹`. -/
noncomputable def e : Space 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

theorem norm_e : ‖e‖ = 1 := by simp [e]

theorem inner_e_e : inner ℝ e e = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, norm_e]; norm_num

/-- The four-atom measure. -/
noncomputable def ν : Measure (Space 1) :=
  Measure.dirac e + Measure.dirac (-e) + Measure.dirac (Real.sqrt 2 • e)
    + Measure.dirac (-(Real.sqrt 2 • e))

noncomputable def μ : Measure (Space 1) := (4⁻¹ : ENNReal) • ν

theorem integrable_cos (ξ : Space 1) (m : Measure (Space 1)) [IsFiniteMeasure m] :
    Integrable (fun x : Space 1 => Real.cos (2 * Real.pi * inner ℝ ξ x)) m := by
  have hc : Continuous (fun x : Space 1 => Real.cos (2 * Real.pi * inner ℝ ξ x)) := by
    fun_prop
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simpa using Real.abs_cos_le_one _

theorem transform_eq (ξ : Space 1) :
    transform μ ξ = (Real.cos (2 * Real.pi * inner ℝ ξ e)
      + Real.cos (2 * Real.pi * (Real.sqrt 2 * inner ℝ ξ e))) / 2 := by
  unfold transform μ ν
  rw [integral_smul_measure, integral_add_measure (integrable_cos _ _) (integrable_cos _ _),
    integral_add_measure (integrable_cos _ _) (integrable_cos _ _),
    integral_add_measure (integrable_cos _ _) (integrable_cos _ _)]
  simp only [integral_dirac, inner_neg_right, real_inner_smul_right, mul_neg, Real.cos_neg]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

instance : IsProbabilityMeasure μ := by
  constructor
  simp only [μ, ν, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  have : (1 + 1 + 1 + 1 : ENNReal) = 4 := by norm_num
  rw [this]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem support : μ (Metric.closedBall (0 : Space 1) 2)ᶜ = 0 := by
  have hm : MeasurableSet (Metric.closedBall (0 : Space 1) 2)ᶜ :=
    Metric.isClosed_closedBall.measurableSet.compl
  have hs : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h1 : e ∈ Metric.closedBall (0 : Space 1) 2 := by
    rw [mem_closedBall_zero_iff, norm_e]; norm_num
  have h2 : -e ∈ Metric.closedBall (0 : Space 1) 2 := by
    rw [mem_closedBall_zero_iff, norm_neg, norm_e]; norm_num
  have h3 : Real.sqrt 2 • e ∈ Metric.closedBall (0 : Space 1) 2 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_e, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    linarith
  have h4 : -(Real.sqrt 2 • e) ∈ Metric.closedBall (0 : Space 1) 2 := by
    rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.1 h3
  simp only [μ, ν, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hm,
    smul_eq_mul]
  simp [h1, h2, h3, h4]

theorem reflect : Measure.map (fun x : Space 1 => -x) μ = μ := by
  have hneg : Measurable (fun x : Space 1 => -x) := measurable_neg
  unfold μ ν
  rw [Measure.map_smul, Measure.map_add _ _ hneg, Measure.map_add _ _ hneg,
    Measure.map_add _ _ hneg]
  have hd : ∀ a : Space 1, Measure.map (fun x : Space 1 => -x) (Measure.dirac a)
      = Measure.dirac (-a) := fun a => Measure.map_dirac' hneg a
  simp only [hd, neg_neg]
  congr 1
  abel

/-- The transform never takes the value `-1` (or less). -/
theorem neg_one_lt (t : ℝ) :
    -1 < (Real.cos (2 * Real.pi * t) + Real.cos (2 * Real.pi * (Real.sqrt 2 * t))) / 2 := by
  by_contra hcon
  have ha := Real.neg_one_le_cos (2 * Real.pi * t)
  have hb := Real.neg_one_le_cos (2 * Real.pi * (Real.sqrt 2 * t))
  have hA : Real.cos (2 * Real.pi * t) = -1 := by linarith
  have hB : Real.cos (2 * Real.pi * (Real.sqrt 2 * t)) = -1 := by linarith
  obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.1 hA
  obtain ⟨m, hm⟩ := Real.cos_eq_neg_one_iff.1 hB
  have hpi := Real.pi_pos
  have ht : t = 1 / 2 + k := by
    have : Real.pi * (2 * t) = Real.pi * (1 + 2 * k) := by linarith
    have := mul_left_cancel₀ hpi.ne' this
    linarith
  have hst : Real.sqrt 2 * t = 1 / 2 + m := by
    have : Real.pi * (2 * (Real.sqrt 2 * t)) = Real.pi * (1 + 2 * m) := by linarith
    have := mul_left_cancel₀ hpi.ne' this
    linarith
  have hne : (1 + 2 * (k : ℝ)) ≠ 0 := by
    have : ((1 + 2 * k : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : (1 + 2 * k : ℤ) ≠ 0)
    simpa using this
  have hsq : Real.sqrt 2 = ((1 + 2 * m : ℤ) : ℝ) / ((1 + 2 * k : ℤ) : ℝ) := by
    push_cast
    rw [eq_div_iff hne]
    rw [ht] at hst
    linarith
  have hirr := irrational_sqrt_two
  rw [hsq] at hirr
  exact hirr ⟨((1 + 2 * m : ℤ) : ℚ) / ((1 + 2 * k : ℤ) : ℚ), by push_cast; rfl⟩

/-- Values arbitrarily close to `-1` are attained. -/
theorem exists_lt (v : ℝ) (hv : -1 < v) : ∃ t : ℝ,
    (Real.cos (2 * Real.pi * t) + Real.cos (2 * Real.pi * (Real.sqrt 2 * t))) / 2 < v := by
  have hdense : Dense (AddSubgroup.closure {Real.sqrt 2, 1} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff]; simpa using irrational_sqrt_two
  let g : ℝ → ℝ := fun x => (-1 + Real.cos (2 * Real.pi * (x + Real.sqrt 2 / 2))) / 2
  have hg : Continuous g := by fun_prop
  have hopen : IsOpen (g ⁻¹' Set.Iio v) := isOpen_Iio.preimage hg
  have hne : (g ⁻¹' Set.Iio v).Nonempty := by
    refine ⟨1 / 2 - Real.sqrt 2 / 2, ?_⟩
    show (-1 + Real.cos (2 * Real.pi * (1 / 2 - Real.sqrt 2 / 2 + Real.sqrt 2 / 2))) / 2 < v
    have : 2 * Real.pi * (1 / 2 - Real.sqrt 2 / 2 + Real.sqrt 2 / 2) = Real.pi := by ring
    rw [this, Real.cos_pi]; linarith
  obtain ⟨x, hxU, hxS⟩ := hdense.inter_open_nonempty _ hopen hne
  obtain ⟨k, m, hkm⟩ := AddSubgroup.mem_closure_pair.1 hxS
  simp only [zsmul_eq_mul, mul_one] at hkm
  refine ⟨1 / 2 + k, ?_⟩
  have h1 : Real.cos (2 * Real.pi * (1 / 2 + k)) = -1 := by
    rw [Real.cos_eq_neg_one_iff]; exact ⟨k, by ring⟩
  have h2 : Real.cos (2 * Real.pi * (Real.sqrt 2 * (1 / 2 + k)))
      = Real.cos (2 * Real.pi * (x + Real.sqrt 2 / 2)) := by
    have : 2 * Real.pi * (Real.sqrt 2 * (1 / 2 + k))
        = 2 * Real.pi * (x + Real.sqrt 2 / 2) - m * (2 * Real.pi) := by
      rw [← hkm]; ring
    rw [this, Real.cos_sub_int_mul_two_pi]
  rw [h1, h2]
  exact hxU

end OMA.P135927

open OMA.P135927 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135927.main) := by
  intro h
  have hsymm : ∀ x : OMA.S_mo_135927.Space 1,
      x ∈ Metric.closedBall (0 : OMA.S_mo_135927.Space 1) 2 ↔
        -x ∈ Metric.closedBall (0 : OMA.S_mo_135927.Space 1) 2 := by
    intro x; simp only [mem_closedBall_zero_iff, norm_neg]
  have hint : (interior (Metric.closedBall (0 : OMA.S_mo_135927.Space 1) 2)).Nonempty :=
    ⟨0, mem_interior.2 ⟨Metric.ball 0 2, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
  obtain ⟨ξ, hξ⟩ := h 1 (Metric.closedBall 0 2) (isCompact_closedBall 0 2)
    (convex_closedBall 0 2) hint hsymm μ support reflect
  obtain ⟨t, ht⟩ := exists_lt _ (transform_eq ξ ▸ neg_one_lt (inner ℝ ξ e))
  have h2 := hξ (t • e)
  rw [transform_eq (t • e), real_inner_smul_left, inner_e_e, mul_one] at h2
  linarith

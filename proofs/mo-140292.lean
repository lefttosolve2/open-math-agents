import OMAStatements.S_mo_140292
import Mathlib

namespace OMA.P140292

open OMA.S_mo_140292 Real MeasureTheory Set

theorem F_eq_fract {x : ℝ} (hx : Int.fract x ≠ 0) : F x = Int.fract x := by
  have hf0 : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx)
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  set f := Int.fract x with hf
  have hxe : π * x = π * f + (⌊x⌋ : ℝ) * π := by
    rw [hf, Int.fract]
    ring
  have hpf : 0 < π * f := mul_pos Real.pi_pos hf0
  have hpf1 : π * f < π := by nlinarith [Real.pi_pos]
  have hcot : Real.cot (π * x) = Real.tan (π / 2 - π * f) := by
    have hn : ((-1 : ℝ) ^ ⌊x⌋) ≠ 0 := zpow_ne_zero _ (by norm_num)
    rw [hxe, Real.cot_eq_cos_div_sin, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi,
      mul_div_mul_left _ _ hn, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub,
      Real.cos_pi_div_two_sub]
  unfold F
  rw [hcot, Real.arctan_tan (by linarith) (by linarith)]
  field_simp
  ring

theorem fract_ae : ∀ᵐ x ∂(volume : Measure ℝ), Int.fract x ≠ 0 := by
  rw [ae_iff]
  have hsub : {a : ℝ | ¬ Int.fract a ≠ 0} ⊆ Set.range (Int.cast : ℤ → ℝ) := by
    intro a ha
    simp only [ne_eq, not_not, Set.mem_setOf_eq] at ha
    refine ⟨⌊a⌋, ?_⟩
    have := Int.floor_add_fract a
    rw [ha, add_zero] at this
    exact this
  exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)

theorem solution_aux (s : ℂ) (hs : 1 < s.re) : Z s = riemannZeta s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
    linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have h' : s = 1 := by linear_combination h
    rw [h'] at hs
    simp at hs
  have ha1 : (-(s + 1)).re < -1 := by
    simp
    linarith
  have ha2 : (-s).re < -1 := by
    simp
    linarith
  have hwI : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt ha1 one_pos
  have hvI : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt ha2 one_pos
  have hwint : ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-(s + 1)) = 1 / s := by
    rw [integral_Ioi_cpow_of_lt ha1 one_pos, Complex.ofReal_one, Complex.one_cpow]
    have e : -(s + 1) + 1 = -s := by ring
    rw [e, neg_div_neg_eq]
  have hvint : ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt ha2 one_pos, Complex.ofReal_one, Complex.one_cpow]
    have e : -s + 1 = -(s - 1) := by ring
    rw [e, neg_div_neg_eq]
  -- the fractional part integrand
  have hm : Measurable (fun t : ℝ => ((1 / 2 - Int.fract t : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_const.sub measurable_fract)
  have hII : IntegrableOn (fun t : ℝ => ((1 / 2 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Ioi 1) := by
    refine Integrable.mono' hwI.norm (hm.aestronglyMeasurable.mul hwI.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall (fun t => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h0 := Int.fract_nonneg t
    have h1 := Int.fract_lt_one t
    have hab : |1 / 2 - Int.fract t| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_of_le_one_left (norm_nonneg _) hab
  -- step A: replace F by the fractional part
  have hJ : ∫ x in Ioi (1 : ℝ), ((1 / 2 - F x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1) =
      ∫ t in Ioi (1 : ℝ), ((1 / 2 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    apply setIntegral_congr_ae measurableSet_Ioi
    filter_upwards [fract_ae] with t ht _
    rw [F_eq_fract ht, Complex.cpow_neg, div_eq_mul_inv]
  -- step B: the zeta function as an integral of the floor function
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(1 : ℕ → ℂ) k‖) =O[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    have e : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(1 : ℕ → ℂ) k‖) =
        fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
      funext n
      simp
    rw [e]
    try exact Asymptotics.isBigO_refl _ _
  have hz : riemannZeta s =
      s * ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1)) := by
    rw [← LSeries_one_eq_riemannZeta hs]
    exact LSeries_eq_mul_integral' 1 zero_le_one hs hO
  -- step C: split the floor integrand
  have hK : ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1)) =
      ∫ t in Ioi (1 : ℝ), ((t : ℂ) ^ (-s) - 1 / 2 * (t : ℂ) ^ (-(s + 1)) +
        ((1 / 2 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht1 : 1 < t := ht
    have hsum : (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) = ((⌊t⌋₊ : ℕ) : ℂ) := by
      simp
    have h1 : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
      rw [natCast_floor_eq_intCast_floor (by linarith), Int.fract]
      ring
    have h2 : ((⌊t⌋₊ : ℕ) : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
      have := congrArg (fun r : ℝ => (r : ℂ)) h1
      push_cast at this
      exact this
    have ht0 : (t : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith : t ≠ 0)
    have hv : (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      have e : -s = 1 + -(s + 1) := by ring
      rw [e, Complex.cpow_add _ _ ht0, Complex.cpow_one]
    beta_reduce
    rw [hsum, h2, hv]
    push_cast
    ring
  have hKv : ∫ t in Ioi (1 : ℝ), ((t : ℂ) ^ (-s) - 1 / 2 * (t : ℂ) ^ (-(s + 1)) +
        ((1 / 2 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      1 / (s - 1) - 1 / 2 * (1 / s) +
        ∫ t in Ioi (1 : ℝ), ((1 / 2 - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    rw [integral_add, integral_sub, integral_const_mul, hvint, hwint]
    · exact hvI
    · exact hwI.const_mul _
    · exact hvI.sub (hwI.const_mul _)
    · exact hII
  unfold Z
  rw [hJ, hz, hK, hKv]
  field_simp

end OMA.P140292

theorem OMA.solution : type_of% @OMA.S_mo_140292.main := by
  intro s hs
  exact OMA.P140292.solution_aux s hs

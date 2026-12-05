import OMAStatements.S_mo_222365
import Mathlib

namespace OMA.Aux222365

open OMA.S_mo_222365

section FieldPart

variable {K : Type*} [Field K]

lemma cz_aux (q A B C w : K) (h0 : q ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hw : w ≠ 0) : q^3 * (A/(B*C*w)) / (-q^2*(A/(B*C))) = -q/w := by
  field_simp

lemma a_qq (q : K) (h : Regular q) : a q q = q/(1-2*q) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  unfold a R1
  field_simp

lemma one_sub_a_qq (q : K) (h : Regular q) : 1 - a q q = (1-3*q)/(1-2*q) := by
  rw [a_qq q h]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  rw [eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
  ring

lemma c_qq (q : K) (h : Regular q) :
    c q q = -q^2*((1-2*q^2)/((1-2*q)*(1-3*q^2))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  unfold c R3
  have e : q - 2*q = -q := by ring
  rw [e]
  field_simp

lemma b_qq (q : K) : b q q = 0 := by
  unfold b R2
  simp

lemma c_qq_ne (q : K) (h : Regular q) : c q q ≠ 0 := by
  rw [c_qq q h]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h0)) (div_ne_zero h4 (mul_ne_zero h2 h3))

lemma one_sub_a_ne (q : K) (h : Regular q) : 1 - a q q ≠ 0 := by
  rw [one_sub_a_qq q h]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact div_ne_zero h5 h2

lemma orig_qq (q : K) (f : K → K) :
    original q f q = R0 q q + a q q * f q + c q q * f (2*q^2) := by
  unfold original
  rw [b_qq]
  ring

lemma bad_sub (q : K) (h : Regular q) (f : K → K) (z : K) :
    bad q f z - original q f z = (c z q / c q q)*(f q-original q f q) := by
  have hc := c_qq_ne q h
  rw [orig_qq]
  unfold bad original
  field_simp
  ring

lemma good_sub (q : K) (h : Regular q) (f : K → K) (z : K) :
    good q f z - original q f z = (a z q / (1-a q q))*(original q f q-f q) := by
  have hc := one_sub_a_ne q h
  rw [orig_qq]
  unfold good original
  field_simp
  ring

lemma repaired_eq (q : K) (h : Regular q) (f : K → K) (z : K) :
    repaired q f z = original q f z := by
  have hc := c_qq_ne q h
  unfold repaired
  rw [orig_qq]
  unfold original
  field_simp
  ring

lemma bad_qq (q : K) (h : Regular q) (g : K → K) : bad q g q = g q := by
  have hc := c_qq_ne q h
  unfold bad
  rw [b_qq]
  field_simp
  ring

lemma bad_iter (q : K) (h : Regular q) (f : K → K) (n : ℕ) :
    ((bad q)^[n] f) q = f q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', bad_qq q h, ih]

lemma regAt_qq (q : K) (h : Regular q) : RegularAt q q := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · have e : q - 2*q = -q := by ring
    rw [e]
    exact neg_ne_zero.mpr h0
  · have e : 1 - 2*q*q = 1 - 2*q^2 := by ring
    rw [e]
    exact h4

lemma fixed_bad (q : K) (h : Regular q) (f : K → K)
    (hf : FixedOnRegular original q f) : FixedOnRegular bad q f := by
  intro z hz
  have h1 := hf q (regAt_qq q h)
  have h2 := bad_sub q h f z
  rw [h1, sub_self, mul_zero, sub_eq_zero] at h2
  rw [h2]
  exact hf z hz

lemma fixed_good (q : K) (h : Regular q) (f : K → K) :
    FixedOnRegular good q f ↔ FixedOnRegular original q f := by
  constructor
  · intro hg z hz
    have h1 := hg q (regAt_qq q h)
    have h2 := good_sub q h f q
    have hne := one_sub_a_ne q h
    rw [h1] at h2
    have h3 : (f q - original q f q) * (1 - a q q) = a q q * (original q f q - f q) := by
      rw [h2]
      field_simp
    have h4 : original q f q - f q = 0 := by linear_combination -h3
    have h5 := good_sub q h f z
    rw [h4, mul_zero, sub_eq_zero] at h5
    rw [← h5]
    exact hg z hz
  · intro ho z hz
    have h1 := ho q (regAt_qq q h)
    have h2 := good_sub q h f z
    rw [h1, sub_self, mul_zero, sub_eq_zero] at h2
    rw [h2]
    exact ho z hz

lemma bad_zero (q : K) (h : Regular q) (z : K) (hz : RegularAt q z) :
    (z-2*q)*r0Denominator z q*r0Denominator q q*bad q (fun _ => 0) z =
      (z-2*q)*r0Denominator q q*r0Numerator z q +
        q*r0Denominator z q*r0Numerator q q := by
  have hreg := h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨z1, z2, z3⟩ := hz
  have hDz : r0Denominator z q ≠ 0 := by
    unfold r0Denominator
    exact mul_ne_zero (mul_ne_zero h3 z1) z3
  have hDq : r0Denominator q q ≠ 0 := by
    unfold r0Denominator
    refine mul_ne_zero (mul_ne_zero h3 h1) ?_
    have e : 1 - 2*q*q = 1 - 2*q^2 := by ring
    rw [e]
    exact h4
  have hcz : c z q / c q q = -q/(z-2*q) := by
    rw [c_qq q hreg]
    unfold c R3
    exact cz_aux q (1-2*q^2) (1-2*q) (1-3*q^2) (z-2*q) h0 h4 h2 h3 z2
  have hbad : bad q (fun _ => 0) z =
      r0Numerator z q / r0Denominator z q +
        q/(z-2*q) * (r0Numerator q q / r0Denominator q q) := by
    unfold bad R0
    simp only [mul_zero, add_zero, zero_sub]
    have e : c z q * (-(r0Numerator q q / r0Denominator q q) / c q q) =
        -(c z q / c q q) * (r0Numerator q q / r0Denominator q q) := by ring
    rw [e, hcz]
    ring
  rw [hbad]
  field_simp

end FieldPart

lemma regular_real (q : ℝ) (h0 : 0 < q) (h1 : q < 1/4) : Regular q := by
  have hq2 : q^2 < 1/16 := by nlinarith
  refine ⟨h0.ne', ?_, ?_, ?_, ?_, ?_⟩
  · exact (by linarith : (0:ℝ) < 1 - q).ne'
  · exact (by linarith : (0:ℝ) < 1 - 2*q).ne'
  · exact (by linarith : (0:ℝ) < 1 - 3*q^2).ne'
  · exact (by linarith : (0:ℝ) < 1 - 2*q^2).ne'
  · exact (by linarith : (0:ℝ) < 1 - 3*q).ne'

lemma lin_aux (G H J : Series) (h : (Z - 2*Q) * G = (Z - 2*Q) * H + Q * J) :
    MvPowerSeries.constantCoeff J = 0 := by
  have e : (MvPowerSeries.X 1 : Series) * (G - H) = MvPowerSeries.X 0 * (J + 2 * (G - H)) := by
    unfold Z Q at h
    linear_combination h
  have e0 := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) e
  have e1 := congrArg (MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1)) e
  have n01 : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single (0 : Fin 2) 1) := by
    intro hle
    have := hle 1
    simp at this
  have n10 : ¬ (Finsupp.single (0 : Fin 2) 1 ≤ Finsupp.single (1 : Fin 2) 1) := by
    intro hle
    have := hle 0
    simp at this
  rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul,
    MvPowerSeries.coeff_monomial_mul] at e0 e1
  rw [if_neg n01, if_pos le_rfl] at e0
  rw [if_pos le_rfl, if_neg n10] at e1
  simp only [tsub_self, one_mul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, map_sub,
    map_mul, map_ofNat] at e0 e1
  linear_combination -e0 - 2 * e1

lemma no_bad : ¬ ∃ f : Series, BadFirstSeries f := by
  rintro ⟨f, hf⟩
  unfold BadFirstSeries at hf
  have h1 := lin_aux (denominator0 Z Q * denominator0 Q Q * f)
    (denominator0 Q Q * numerator0 Z Q) (denominator0 Z Q * numerator0 Q Q)
    (by linear_combination hf)
  simp [denominator0, numerator0, r0Denominator, r0Numerator, Z, Q] at h1

lemma order_bad : badDenominatorSeries.order = 2 := by
  unfold badDenominatorSeries
  have hu : IsUnit ((1-2*PowerSeries.X^2) *
      ((1-2*PowerSeries.X)*(1-3*PowerSeries.X^2))⁻¹ : PowerSeries ℚ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [PowerSeries.constantCoeff_inv]
  rw [PowerSeries.order_mul, PowerSeries.order_neg, PowerSeries.order_X_pow,
    PowerSeries.order_zero_of_unit hu]
  simp

lemma order_good : goodDenominatorSeries.order = 0 := by
  unfold goodDenominatorSeries
  apply PowerSeries.order_zero_of_unit
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [PowerSeries.constantCoeff_inv]

end OMA.Aux222365

theorem OMA.solution : type_of% @OMA.S_mo_222365.main := by
  refine ⟨?_, OMA.Aux222365.regular_real, OMA.Aux222365.no_bad,
    OMA.Aux222365.order_bad, OMA.Aux222365.order_good⟩
  intro K _ q h
  refine ⟨⟨OMA.Aux222365.a_qq q h, OMA.Aux222365.one_sub_a_qq q h, OMA.Aux222365.c_qq q h⟩,
    ?_, OMA.Aux222365.bad_iter q h, OMA.Aux222365.fixed_bad q h, OMA.Aux222365.fixed_good q h,
    OMA.Aux222365.bad_zero q h⟩
  intro f z _
  exact ⟨OMA.Aux222365.bad_sub q h f z, OMA.Aux222365.good_sub q h f z,
    OMA.Aux222365.repaired_eq q h f z⟩

import OMAStatements.S_mo_222365
import Mathlib

namespace OMA.H222365
open OMA.S_mo_222365

lemma real_reg (q : ℝ) (h0 : 0 < q) (h1 : q < 1 / 4) : Regular q := by
  refine ⟨h0.ne', ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> nlinarith

open MvPowerSeries in
lemma no_series : ¬ ∃ f : Series, BadFirstSeries f := by
  rintro ⟨f, hf⟩
  unfold BadFirstSeries numerator0 denominator0 r0Numerator r0Denominator Q Z at hf
  have e1 := congrArg (fun g => constantCoeff (pderiv ℚ (0 : Fin 2) g)) hf
  have e2 := congrArg (fun g => constantCoeff (pderiv ℚ (1 : Fin 2) g)) hf
  simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self, pderiv_X_of_ne, map_ofNat] at e1 e2
  linarith

lemma orders : badDenominatorSeries.order = 2 ∧ goodDenominatorSeries.order = 0 := by
  constructor
  · unfold badDenominatorSeries
    rw [neg_mul, PowerSeries.order_neg, PowerSeries.order_mul, PowerSeries.order_X_pow,
      PowerSeries.order_zero_of_unit]
    · simp
    · rw [PowerSeries.isUnit_iff_constantCoeff]
      simp
  · unfold goodDenominatorSeries
    apply PowerSeries.order_zero_of_unit
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp

end OMA.H222365

open OMA.H222365 OMA.S_mo_222365 in
theorem OMA.solution : type_of% @OMA.S_mo_222365.main := by
  refine ⟨fun K _ q hq => ?_, real_reg, no_series, orders⟩
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := id hq
  have bqq : b q q = 0 := by simp [b, R2]
  have aqq : a q q = q / (1 - 2 * q) := by unfold a R1; field_simp
  have one : 1 - a q q = (1 - 3 * q) / (1 - 2 * q) := by
    rw [aqq, eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]; ring
  have cqq : c q q = -q ^ 2 * ((1 - 2 * q ^ 2) / ((1 - 2 * q) * (1 - 3 * q ^ 2))) := by
    unfold c R3
    rw [show q - 2 * q = -q by ring]
    field_simp
  have hc : c q q ≠ 0 := by
    rw [cqq]
    exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ h0)) (div_ne_zero h4 (mul_ne_zero h2 h3))
  have ha : 1 - a q q ≠ 0 := by rw [one]; exact div_ne_zero h5 h2
  have rq : RegularAt q q := ⟨h1, fun h => h0 (by linear_combination -h), fun h => h4 (by linear_combination h)⟩
  have oq (f : K → K) : original q f q = R0 q q + a q q * f q + c q q * f (2 * q ^ 2) := by
    unfold original; rw [bqq]; ring
  have bs (f : K → K) (z : K) :
      bad q f z - original q f z = (c z q / c q q) * (f q - original q f q) := by
    rw [oq]; unfold bad original; field_simp; ring
  have gs (f : K → K) (z : K) :
      good q f z - original q f z = (a z q / (1 - a q q)) * (original q f q - f q) := by
    rw [oq]; unfold good original; field_simp; ring
  have baq (f : K → K) : bad q f q = f q := by
    unfold bad; rw [bqq]; field_simp; ring
  refine ⟨⟨aqq, one, cqq⟩, fun f z _ => ⟨bs f z, gs f z, ?_⟩, fun f n => ?_,
    fun f h z hz => ?_, fun f => ⟨fun h => ?_, fun h z hz => ?_⟩, fun z hz => ?_⟩
  · unfold repaired; rw [oq]; unfold original; field_simp; ring
  · induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', baq, ih]
  · have e := bs f z
    rw [h z hz, h q rq, sub_self, mul_zero, sub_eq_zero] at e
    exact e
  · have hq' : original q f q = f q := by
      have e := gs f q
      rw [h q rq] at e
      have e2 : (f q - original q f q) * (1 - a q q) = a q q * (original q f q - f q) := by
        rw [e]; field_simp
      linear_combination -e2
    intro z hz
    have e := gs f z
    rw [h z hz, hq', sub_self, mul_zero, sub_eq_zero] at e
    exact e.symm
  · have e := gs f z
    rw [h z hz, h q rq, sub_self, mul_zero, sub_eq_zero] at e
    exact e
  · obtain ⟨g1, g2, g3⟩ := hz
    have hcz : c z q / c q q = -q / (z - 2 * q) := by
      rw [div_eq_div_iff hc g2]
      unfold c R3
      rw [show q - 2 * q = -q by ring]
      generalize 1 - 2 * q ^ 2 = A
      generalize 1 - 2 * q = B at h2 ⊢
      generalize 1 - 3 * q ^ 2 = C at h3 ⊢
      generalize z - 2 * q = Y at g2 ⊢
      field_simp
    have hDz : r0Denominator z q ≠ 0 := mul_ne_zero (mul_ne_zero h3 g1) g3
    have hDq : r0Denominator q q ≠ 0 := mul_ne_zero (mul_ne_zero h3 h1) rq.2.2
    have e : bad q (fun _ => 0) z = R0 z q - (c z q / c q q) * R0 q q := by
      unfold bad; field_simp; ring
    rw [e, hcz]
    unfold R0
    field_simp
    ring

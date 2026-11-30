import OMAStatements.S_mo_63919
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

-- Problem: volume of positive definite 2×2 matrices with entries in [-1,1] (MathOverflow 63919)
-- Credit: @yhay81
-- The set is the region between -√(ac) and √(ac) over (0,1]², so its volume is
-- ∫∫ 2√a√c = 2 (∫₀¹ √x dx)² = 2 · (2/3)² = 8/9.

namespace OMA.P63919

open MeasureTheory Set

theorem set_eq :
    {p : (ℝ × ℝ) × ℝ | p.1.1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      p.1.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧
      0 < p.1.1 ∧ 0 < p.1.2 ∧ p.2 ^ 2 < p.1.1 * p.1.2} =
    regionBetween (fun q : ℝ × ℝ => -Real.sqrt (q.1 * q.2)) (fun q => Real.sqrt (q.1 * q.2))
      (Ioc 0 1 ×ˢ Ioc 0 1) := by
  ext ⟨⟨a, c⟩, b⟩
  simp only [mem_ofPred_eq, regionBetween, mem_prod, mem_Ioc, mem_Icc, mem_Ioo]
  constructor
  · rintro ⟨⟨_, ha1⟩, ⟨_, hc1⟩, _, ha, hc, hb⟩
    have hlt : |b| < Real.sqrt (a * c) := by
      rw [Real.lt_sqrt (abs_nonneg b), sq_abs]; exact hb
    exact ⟨⟨⟨ha, ha1⟩, ⟨hc, hc1⟩⟩, by linarith [neg_abs_le b], by linarith [le_abs_self b]⟩
  · rintro ⟨⟨⟨ha, ha1⟩, ⟨hc, hc1⟩⟩, h1, h2⟩
    have hlt : |b| < Real.sqrt (a * c) := abs_lt.2 ⟨h1, h2⟩
    rw [Real.lt_sqrt (abs_nonneg b), sq_abs] at hlt
    have hac : a * c ≤ 1 := by nlinarith
    refine ⟨⟨by linarith, ha1⟩, ⟨by linarith, hc1⟩, ⟨?_, ?_⟩, ha, hc, hlt⟩ <;> nlinarith

theorem sqrt_int : ∫ x in Ioc (0 : ℝ) 1, Real.sqrt x = 2 / 3 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have : (fun x : ℝ => Real.sqrt x) = fun x => x ^ (1 / 2 : ℝ) := by
    funext x; rw [Real.sqrt_eq_rpow]
  rw [this, integral_rpow (Or.inl (by norm_num))]
  norm_num

end OMA.P63919

open OMA.P63919 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_63919.main := by
  rw [set_eq, Measure.volume_eq_prod]
  have hs : MeasurableSet (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := measurableSet_Ioc.prod measurableSet_Ioc
  have hcont : Continuous fun q : ℝ × ℝ => Real.sqrt (q.1 * q.2) := by fun_prop
  have hint : IntegrableOn (fun q : ℝ × ℝ => Real.sqrt (q.1 * q.2)) (Ioc 0 1 ×ˢ Ioc 0 1) := by
    apply IntegrableOn.mono_set _ (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [volume_regionBetween_eq_integral (f := fun q : ℝ × ℝ => -Real.sqrt (q.1 * q.2)) hint.neg hint hs
    (fun (q : ℝ × ℝ) _ => by linarith [Real.sqrt_nonneg (q.1 * q.2)])]
  congr 1
  have e : ∫ y in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1,
      ((fun q : ℝ × ℝ => Real.sqrt (q.1 * q.2)) - fun q : ℝ × ℝ => -Real.sqrt (q.1 * q.2)) y =
      ∫ y in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, (2 * Real.sqrt y.1) * Real.sqrt y.2 := by
    apply setIntegral_congr_fun hs
    intro q hq
    show Real.sqrt (q.1 * q.2) - -Real.sqrt (q.1 * q.2) = _
    rw [Real.sqrt_mul hq.1.1.le]
    ring
  rw [e, Measure.volume_eq_prod, setIntegral_prod_mul (fun x : ℝ => 2 * Real.sqrt x) (fun y : ℝ => Real.sqrt y),
    integral_const_mul, sqrt_int]
  norm_num

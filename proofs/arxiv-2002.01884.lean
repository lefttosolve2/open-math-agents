import OMAStatements.S_arxiv_2002_01884
import Mathlib
open Set ProbabilityTheory MeasureTheory OMA.S_arxiv_2002_01884

private theorem exp_tail (x : ℝ) (hx : 0 ≤ x) :
    (gammaMeasure 1 1).real (Ioi x) = Real.exp (-x) := by
  rw [Measure.real_def, gammaMeasure, withDensity_apply _ measurableSet_Ioi]
  have h : ∫⁻ t in Ioi x, gammaPDF 1 1 t = ∫⁻ t in Ioi x, ENNReal.ofReal (Real.exp (-t)) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp [gammaPDF, gammaPDFReal, hx.trans (le_of_lt ht), Real.Gamma_one]
  rw [h, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi x) (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le), integral_exp_neg_Ioi, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private theorem exp_cdf (x : ℝ) (hx : 0 ≤ x) :
    (gammaMeasure 1 1).real (Iic x) = 1 - Real.exp (-x) := by
  letI := isProbabilityMeasure_gammaMeasure (a := 1) (r := 1) (by norm_num) (by norm_num)
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, exp_tail x hx]
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2002_01884.main) := by
  intro H
  let c : ℝ := 10001 / 10000
  obtain ⟨_, _, _, hlow, _⟩ := (H.2 (1/2) 1 (by norm_num) (by norm_num)).2 c (by norm_num [c])
  norm_num at hlow
  let X := 8 * Real.log 2
  let Y := Real.log 2 + 1 / 100
  let μ := gammaMeasure 1 1
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  have hX : μ.real (Iic X) = 255 / 256 := by
    rw [show μ = gammaMeasure 1 1 from rfl, exp_cdf X (by dsimp [X]; positivity)]
    dsimp [X]
    rw [Real.exp_neg, show (8:ℝ) = (↑(8:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  have hY : 51 / 101 ≤ μ.real (Iic Y) := by
    rw [show μ = gammaMeasure 1 1 from rfl, exp_cdf Y (by dsimp [Y]; positivity)]
    dsimp [Y]
    rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2)]
    have ht := Real.add_one_le_exp (1/100 : ℝ)
    have hp : 0 < 2 * Real.exp (1/100) := by positivity
    rw [inv_eq_one_div]
    have hh : 1 / (2 * Real.exp (1/100)) ≤ 50 / 101 := (div_le_iff₀ hp).2 (by linarith)
    linarith
  let a := 1 * (c - 1) / c
  let b := 1 * (c + 1) / c
  let f := fun p : ℝ × ℝ => a * p.1 + b * p.2
  have hsub : Iic X ×ˢ Iic Y ⊆ f ⁻¹' Iic (141/100) := by
    rintro ⟨x,y⟩ ⟨hx, hy⟩
    change x ≤ 8 * Real.log 2 at hx
    change y ≤ Real.log 2 + 1/100 at hy
    change a*x + b*y ≤ 141/100
    norm_num [a,b,c]
    linarith [Real.log_two_lt_d9]
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hm : 1/2 ≤ (linearGamma 1 a b).real (Iic (141/100)) := by
    change 1/2 ≤ (((μ.prod μ).map f) (Iic (141/100))).toReal
    rw [Measure.map_apply hf measurableSet_Iic]
    have h := ENNReal.toReal_mono (measure_ne_top (μ.prod μ) _) (measure_mono hsub : (μ.prod μ) _ ≤ _)
    rw [Measure.prod_prod, ENNReal.toReal_mul] at h
    change μ.real (Iic X) * μ.real (Iic Y) ≤ _ at h
    rw [hX] at h
    linarith
  have hm' : median (linearGamma 1 a b) ≤ 141/100 := by
    unfold median
    by_cases hb : BddBelow {x : ℝ | 1 / 2 ≤ (linearGamma 1 a b).real (Iic x)}
    · exact csInf_le hb hm
    · rw [Real.sInf_of_not_bddBelow hb]; norm_num
  have hid : mcKayMedian (1/2) 1 c = median (linearGamma 1 a b) := by norm_num [mcKayMedian,a,b]
  rw [hid] at hlow
  have he : Real.exp (-(Real.log 2) / 2) ^ 2 = 1/2 := by
    rw [sq, ← Real.exp_add, show -Real.log 2 / 2 + -Real.log 2 / 2 = -Real.log 2 by ring, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  nlinarith [Real.exp_pos (-Real.log 2 / 2), sq_nonneg (2*Real.exp (-Real.log 2 / 2) - 141/100)]

import OMAStatements.S_mo_282661
import Mathlib

open MeasureTheory

noncomputable def OMA.flow (x t : ℝ) : ℝ :=
  x * Real.exp t / Real.sqrt (1 + x ^ 2 * (Real.exp (2 * t) - 1))

lemma OMA.flow_den_pos (x t : ℝ) (ht : 0 ≤ t) :
    0 < 1 + x ^ 2 * (Real.exp (2 * t) - 1) := by
  have h1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have h2 := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h1)
  linarith

lemma OMA.flow_deriv (x t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (OMA.flow x) (OMA.flow x t - (OMA.flow x t) ^ 3) t := by
  have hpos := OMA.flow_den_pos x t ht
  have hs0 : Real.sqrt (1 + x ^ 2 * (Real.exp (2 * t) - 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  have hu : HasDerivAt (fun t => x * Real.exp t) (x * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul x
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) (2 * 1) t := (hasDerivAt_id' t).const_mul 2
  have he : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (Real.exp (2 * t) * (2 * 1)) t := h2.exp
  have hD : HasDerivAt (fun t : ℝ => 1 + x ^ 2 * (Real.exp (2 * t) - 1))
      (x ^ 2 * (Real.exp (2 * t) * (2 * 1))) t :=
    ((he.sub_const 1).const_mul (x ^ 2)).const_add 1
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (1 + x ^ 2 * (Real.exp (2 * t) - 1)))
      (x ^ 2 * (Real.exp (2 * t) * (2 * 1)) /
        (2 * Real.sqrt (1 + x ^ 2 * (Real.exp (2 * t) - 1)))) t := hD.sqrt hpos.ne'
  have hdiv : HasDerivAt (OMA.flow x)
      ((x * Real.exp t * Real.sqrt (1 + x ^ 2 * (Real.exp (2 * t) - 1)) -
        x * Real.exp t * (x ^ 2 * (Real.exp (2 * t) * (2 * 1)) /
          (2 * Real.sqrt (1 + x ^ 2 * (Real.exp (2 * t) - 1))))) /
        Real.sqrt (1 + x ^ 2 * (Real.exp (2 * t) - 1)) ^ 2) t := hu.fun_div hs hs0
  have hE : Real.exp (2 * t) = Real.exp t ^ 2 := by
    rw [two_mul, Real.exp_add]; ring
  refine hdiv.congr_deriv ?_
  simp only [OMA.flow]
  generalize Real.sqrt (1 + x ^ 2 * (Real.exp (2 * t) - 1)) = s at hs0 ⊢
  rw [hE]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_282661.main := by
  refine ⟨OMA.flow, ?_, OMA.flow_deriv, ?_⟩
  · intro x
    simp [OMA.flow]
  · intro ε hε
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have hE : Real.exp (2 * 1) = Real.exp 1 ^ 2 := by rw [two_mul, Real.exp_add]; ring
    have hcontF : Continuous (fun x : ℝ => OMA.flow x 1) := by
      apply Continuous.div (by fun_prop) (Real.continuous_sqrt.comp (by fun_prop))
      intro x
      exact (Real.sqrt_pos.mpr (OMA.flow_den_pos x 1 zero_le_one)).ne'
    have hcont : Continuous (fun x : ℝ => x - OMA.flow x 1) := continuous_id.sub hcontF
    have h0 : (0:ℝ) - OMA.flow 0 1 = 0 := by simp [OMA.flow]
    have hm1 : (-1:ℝ) - OMA.flow (-1) 1 = 0 := by
      have h3 : Real.sqrt (1 + (-1:ℝ) ^ 2 * (Real.exp (2 * 1) - 1)) = Real.exp 1 := by
        rw [hE]
        have h4 : (1:ℝ) + (-1) ^ 2 * (Real.exp 1 ^ 2 - 1) = Real.exp 1 ^ 2 := by ring
        rw [h4, Real.sqrt_sq (Real.exp_pos 1).le]
      unfold OMA.flow
      rw [h3, mul_div_assoc, div_self (Real.exp_pos 1).ne']
      norm_num
    have hmid : 0 < (-1/2:ℝ) - OMA.flow (-1/2) 1 := by
      have hpos := OMA.flow_den_pos (-1/2) 1 zero_le_one
      have hs : Real.sqrt (1 + (-1/2:ℝ) ^ 2 * (Real.exp (2 * 1) - 1)) < Real.exp 1 := by
        rw [Real.sqrt_lt' (Real.exp_pos 1), hE]
        nlinarith [mul_pos (sub_pos.mpr he1) (sub_pos.mpr he1)]
      have hspos := Real.sqrt_pos.mpr hpos
      have h5 : OMA.flow (-1/2) 1 < -1/2 := by
        unfold OMA.flow
        rw [div_lt_iff₀ hspos]
        linarith
      linarith
    have hm : 0 < min ε ((-1/2:ℝ) - OMA.flow (-1/2) 1) := lt_min hε hmid
    obtain ⟨c, hc0, hcε, hcm⟩ : ∃ c : ℝ, 0 < c ∧ c < ε ∧
        c < (-1/2:ℝ) - OMA.flow (-1/2) 1 :=
      ⟨min ε ((-1/2:ℝ) - OMA.flow (-1/2) 1) / 2, by linarith,
        by linarith [min_le_left ε ((-1/2:ℝ) - OMA.flow (-1/2) 1)],
        by linarith [min_le_right ε ((-1/2:ℝ) - OMA.flow (-1/2) 1)]⟩
    have hc1 : c ∈ Set.Icc ((fun x : ℝ => x - OMA.flow x 1) (-1))
        ((fun x : ℝ => x - OMA.flow x 1) (-1/2)) := by
      constructor
      · show (-1:ℝ) - OMA.flow (-1) 1 ≤ c
        rw [hm1]; exact hc0.le
      · exact hcm.le
    obtain ⟨a1, ha1, hfa1⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ -1/2)
      hcont.continuousOn hc1
    have hc2 : c ∈ Set.Icc ((fun x : ℝ => x - OMA.flow x 1) 0)
        ((fun x : ℝ => x - OMA.flow x 1) (-1/2)) := by
      constructor
      · show (0:ℝ) - OMA.flow 0 1 ≤ c
        rw [h0]; exact hc0.le
      · exact hcm.le
    obtain ⟨a2, ha2, hfa2⟩ := intermediate_value_Icc' (by norm_num : (-1/2:ℝ) ≤ 0)
      hcont.continuousOn hc2
    have hf1 : a1 - OMA.flow a1 1 = c := hfa1
    have hf2 : a2 - OMA.flow a2 1 = c := hfa2
    have hne : a1 ≠ a2 := by
      intro heq
      have h6 : a1 = -1/2 := le_antisymm ha1.2 (heq ▸ ha2.1)
      rw [h6] at hf1
      linarith
    have hmeas : Measurable (fun x : ℝ => OMA.flow x 1 + c) :=
      (hcontF.add continuous_const).measurable
    refine ⟨c, hc0, hcε, Measure.dirac a1, Measure.dirac a2, inferInstance, inferInstance,
      MeasureTheory.dirac_ne_dirac hne, ?_, ?_⟩
    · rw [Measure.map_dirac' hmeas]
      congr 1
      linarith
    · rw [Measure.map_dirac' hmeas]
      congr 1
      linarith

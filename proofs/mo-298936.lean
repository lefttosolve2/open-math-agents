import OMAStatements.S_mo_298936
import Mathlib

namespace OMA.MO298936P

open MeasureTheory OMA.S_mo_298936

lemma kernel_deriv (ε t : ℝ) : HasDerivAt (kernel ε)
    (-ε * (kernel ε t).1 + (kernel ε t).2, -ε * (kernel ε t).2) t := by
  have he : HasDerivAt (fun t => Real.exp (-ε * t)) (Real.exp (-ε * t) * (-ε)) t := by
    have h := ((hasDerivAt_id t).const_mul (-ε)).exp
    simp only [id, mul_one] at h
    exact h
  have h1 : HasDerivAt (fun t => t * Real.exp (-ε * t))
      (1 * Real.exp (-ε * t) + t * (Real.exp (-ε * t) * (-ε))) t :=
    (hasDerivAt_id t).mul he
  refine (h1.prodMk he).congr_deriv ?_
  ext <;> simp [kernel] <;> ring

lemma input_eq_one {s : ℝ} (h : s ∈ Set.Ioc (0:ℝ) 1) : input s = 1 := by
  unfold input; simp [Set.indicator_of_mem h]

lemma input_eq_zero {s : ℝ} (h : s ∉ Set.Ioc (0:ℝ) 1) : input s = 0 := by
  unfold input; simp [Set.indicator_of_notMem h]

lemma input_nonneg (s : ℝ) : 0 ≤ input s := by
  by_cases h : s ∈ Set.Ioc (0:ℝ) 1
  · rw [input_eq_one h]; norm_num
  · rw [input_eq_zero h]

lemma integrable_input : Integrable input := by
  unfold input
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

lemma setIntegral_input {u : Set ℝ} (hu : MeasurableSet u) (hsub : Set.Ioc (0:ℝ) 1 ⊆ u) :
    ∫ s in u, input s = 1 := by
  unfold input
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
  simp

lemma resp_bound (ε : ℝ) (hε : 0 < ε) (f : ℝ → ℝ) (hf : Integrable f) (t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖response ε f t‖ ≤ ∫ s in (0:ℝ)..t, |f s| := by
  obtain ⟨ht0, ht1⟩ := ht
  have hfi : IntervalIntegrable f volume 0 t := hf.intervalIntegrable
  have habs : IntervalIntegrable (fun s => |f s|) volume 0 t := hfi.abs
  have bnd : ∀ g : ℝ → ℝ, Continuous g → (∀ s ∈ Set.Icc (0:ℝ) t, |g s| ≤ 1) →
      |∫ s in (0:ℝ)..t, f s * g s| ≤ ∫ s in (0:ℝ)..t, |f s| := by
    intro g hg hgb
    have hfg : IntervalIntegrable (fun s => f s * g s) volume 0 t :=
      hfi.mul_continuousOn hg.continuousOn
    calc |∫ s in (0:ℝ)..t, f s * g s| ≤ ∫ s in (0:ℝ)..t, |f s * g s| :=
          intervalIntegral.abs_integral_le_integral_abs ht0
      _ ≤ ∫ s in (0:ℝ)..t, |f s| := by
          apply intervalIntegral.integral_mono_on ht0 hfg.abs habs
          intro s hs
          rw [abs_mul]
          have := hgb s hs
          nlinarith [abs_nonneg (f s), abs_nonneg (g s)]
  have b1 := bnd (fun s => (kernel ε (t - s)).1) (by unfold kernel; fun_prop) (by
    intro s hs
    obtain ⟨hs0, hst⟩ := hs
    simp only [kernel]
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ t - s), abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-ε * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [Real.exp_pos (-ε * (t - s))])
  have b2 := bnd (fun s => (kernel ε (t - s)).2) (by unfold kernel; fun_prop) (by
    intro s hs
    obtain ⟨hs0, hst⟩ := hs
    simp only [kernel]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith))
  unfold response
  rw [norm_prod_le_iff]
  exact ⟨by rw [Real.norm_eq_abs]; exact b1, by rw [Real.norm_eq_abs]; exact b2⟩

lemma big (K : ℝ) : ∃ ε t : ℝ, 0 < ε ∧ 1 < t ∧ K < ‖response ε input t‖ := by
  have hK := abs_nonneg K
  have ht1 : 1 < 3 * |K| + 2 := by linarith
  have htpos : 0 < 3 * |K| + 2 := by linarith
  refine ⟨1 / (3 * |K| + 2), 3 * |K| + 2, by positivity, ht1, ?_⟩
  set t := 3 * |K| + 2 with ht
  have hi1 : ∫ s in (0:ℝ)..t, input s = 1 := by
    rw [intervalIntegral.integral_of_le htpos.le]
    exact setIntegral_input measurableSet_Ioc (Set.Ioc_subset_Ioc_right ht1.le)
  have hlow : (t - 1) * Real.exp (-(1 / t) * t) ≤
      ∫ s in (0:ℝ)..t, input s * (kernel (1 / t) (t - s)).1 := by
    calc (t - 1) * Real.exp (-(1 / t) * t)
        = ∫ s in (0:ℝ)..t, input s * ((t - 1) * Real.exp (-(1 / t) * t)) := by
          rw [intervalIntegral.integral_mul_const, hi1, one_mul]
      _ ≤ ∫ s in (0:ℝ)..t, input s * (kernel (1 / t) (t - s)).1 := by
          apply intervalIntegral.integral_mono_on htpos.le
          · exact (integrable_input.intervalIntegrable (a := 0) (b := t)).mul_const _
          · exact (integrable_input.intervalIntegrable (a := 0) (b := t)).mul_continuousOn
              (by unfold kernel; fun_prop)
          · intro s _
            by_cases hin : s ∈ Set.Ioc (0:ℝ) 1
            · rw [input_eq_one hin, one_mul, one_mul]
              simp only [kernel]
              obtain ⟨hs0, hs1⟩ := hin
              have hpos : 0 < 1 / t := by positivity
              have e1 : Real.exp (-(1 / t) * t) ≤ Real.exp (-(1 / t) * (t - s)) :=
                Real.exp_le_exp.mpr (by nlinarith)
              exact mul_le_mul (by linarith) e1 (Real.exp_pos _).le (by linarith)
            · rw [input_eq_zero hin]
              simp
  have hexp : Real.exp (-(1 / t) * t) = Real.exp (-1) := by
    congr 1
    field_simp
  have he : 1 / 3 < Real.exp (-1) := by
    rw [Real.exp_neg]
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    simpa using h3
  have hK2 : K < (t - 1) * Real.exp (-1) := by
    have h1 : (t - 1) * (1 / 3) < (t - 1) * Real.exp (-1) :=
      mul_lt_mul_of_pos_left he (by linarith)
    have h2 : K ≤ |K| := le_abs_self K
    have h3 : (t - 1) * (1 / 3) = |K| + 1 / 3 := by rw [ht]; ring
    linarith
  calc K < (t - 1) * Real.exp (-1) := hK2
    _ = (t - 1) * Real.exp (-(1 / t) * t) := by rw [hexp]
    _ ≤ ∫ s in (0:ℝ)..t, input s * (kernel (1 / t) (t - s)).1 := hlow
    _ ≤ |∫ s in (0:ℝ)..t, input s * (kernel (1 / t) (t - s)).1| := le_abs_self _
    _ ≤ ‖response (1 / t) input t‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_fst_le (response (1 / t) input t)

theorem solved :
    (∀ ε : ℝ, 0 < ε →
      kernel ε 0 = (0,1) ∧
      (∀ t, HasDerivAt (kernel ε)
        (-ε * (kernel ε t).1 + (kernel ε t).2, -ε * (kernel ε t).2) t) ∧
      (∀ f : ℝ → ℝ, Integrable f → ∀ t ∈ Set.Icc (0:ℝ) 1,
        ‖response ε f t‖ ≤ ∫ s in 0..t, |f s|)) ∧
    Integrable input ∧ (∫ s in Set.Ioi (0:ℝ), |input s|) = 1 ∧
    (∀ K : ℝ, ∃ ε t : ℝ, 0 < ε ∧ 1 < t ∧ K < ‖response ε input t‖) := by
  refine ⟨fun ε hε => ⟨by simp [kernel], fun t => kernel_deriv ε t,
    fun f hf t ht => resp_bound ε hε f hf t ht⟩, integrable_input, ?_, big⟩
  have h : ∀ s, |input s| = input s := fun s => abs_of_nonneg (input_nonneg s)
  simp only [h]
  exact setIntegral_input measurableSet_Ioi (fun s hs => hs.1)

end OMA.MO298936P

theorem OMA.solution : type_of% @OMA.S_mo_298936.main := OMA.MO298936P.solved

import OMAStatements.S_mo_125500
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

namespace OMA.P_mo_125500

open Real MeasureTheory OMA.S_mo_125500

/-- Rewrite `f l x` as a constant multiple of `x * (exp (-2 (x - l/2)^2) - exp (-2 (x + l/2)^2))`. -/
private lemma f_eq_diff (l x : ℝ) :
    f l x = (2 * √2 / (l * √π)) *
      (x * exp (-2 * (x - l / 2) ^ 2) - x * exp (-2 * (x + l / 2) ^ 2)) := by
  unfold f
  rw [Real.sinh_eq]
  have h1 : exp (-(1 / 2) * l ^ 2) * exp (2 * l * x) * exp (-2 * x ^ 2) =
      exp (-2 * (x - l / 2) ^ 2) := by
    rw [← exp_add, ← exp_add]
    congr 1; ring
  have h2 : exp (-(1 / 2) * l ^ 2) * exp (-(2 * l * x)) * exp (-2 * x ^ 2) =
      exp (-2 * (x + l / 2) ^ 2) := by
    rw [← exp_add, ← exp_add]
    congr 1; ring
  calc 4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) *
        ((exp (2 * l * x) - exp (-(2 * l * x))) / 2) * x * exp (-2 * x ^ 2)
      = (2 * √2 / (l * √π)) *
        (x * (exp (-(1 / 2) * l ^ 2) * exp (2 * l * x) * exp (-2 * x ^ 2)) -
         x * (exp (-(1 / 2) * l ^ 2) * exp (-(2 * l * x)) * exp (-2 * x ^ 2))) := by ring
    _ = (2 * √2 / (l * √π)) *
        (x * exp (-2 * (x - l / 2) ^ 2) - x * exp (-2 * (x + l / 2) ^ 2)) := by rw [h1, h2]

private lemma integrable_mul_gaussian (c : ℝ) :
    Integrable (fun x : ℝ => x * exp (-2 * (x - c) ^ 2)) := by
  have hrew : (fun x : ℝ => x * exp (-2 * (x - c) ^ 2)) =
      (fun u : ℝ => (u + c) * exp (-2 * u ^ 2)) ∘ (fun x : ℝ => x - c) := by
    ext x; simp
  rw [hrew]
  have hbase : Integrable (fun u : ℝ => (u + c) * exp (-2 * u ^ 2)) := by
    have hsplit : (fun u : ℝ => (u + c) * exp (-2 * u ^ 2)) =
        (fun u : ℝ => u * exp (-2 * u ^ 2) + c * exp (-2 * u ^ 2)) := by ext u; ring
    rw [hsplit]
    have h1 : Integrable (fun u : ℝ => u * exp (-2 * u ^ 2)) := by
      simpa using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
    have h2 : Integrable (fun u : ℝ => c * exp (-2 * u ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul c
    exact h1.add h2
  exact hbase.comp_sub_right c

private lemma integral_mul_gaussian (c : ℝ) :
    ∫ x : ℝ, x * exp (-2 * (x - c) ^ 2) = c * √(π / 2) := by
  have hshift : ∫ x : ℝ, x * exp (-2 * (x - c) ^ 2) =
      ∫ u : ℝ, (u + c) * exp (-2 * u ^ 2) := by
    have h := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ => (u + c) * exp (-2 * u ^ 2)) c
    simpa only [sub_add_cancel] using h
  rw [hshift]
  have hsplit : (fun u : ℝ => (u + c) * exp (-2 * u ^ 2)) =
      (fun u : ℝ => u * exp (-2 * u ^ 2) + c * exp (-2 * u ^ 2)) := by ext u; ring
  rw [hsplit]
  have h1 : Integrable (fun u : ℝ => u * exp (-2 * u ^ 2)) := by
    simpa using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  have h2 : Integrable (fun u : ℝ => c * exp (-2 * u ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul c
  rw [integral_add h1 h2, integral_const_mul, integral_gaussian (2 : ℝ)]
  have hodd : ∫ u : ℝ, u * exp (-2 * u ^ 2) = 0 := by
    have hneg := MeasureTheory.integral_neg_eq_self (fun u : ℝ => u * exp (-2 * u ^ 2)) (volume : Measure ℝ)
    have hsym : (fun u : ℝ => (-u) * exp (-2 * (-u) ^ 2)) =
        fun u => -(u * exp (-2 * u ^ 2)) := by ext u; ring_nf
    rw [hsym, integral_neg] at hneg
    linarith
  rw [hodd, zero_add]

theorem solution :
    ∀ l : ℝ, 0 < l →
      (∀ x : ℝ, 0 < x → 0 ≤ f l x) ∧ IntegrableOn (f l) (Set.Ioi 0) ∧
        ∫ x in Set.Ioi (0 : ℝ), f l x = 1 := by
  intro l hl
  have hf_int : Integrable (f l) := by
    have hrew : f l = fun x => (2 * √2 / (l * √π)) *
        (x * exp (-2 * (x - l / 2) ^ 2) - x * exp (-2 * (x - (-(l / 2))) ^ 2)) := by
      ext x; rw [f_eq_diff]; ring_nf
    rw [hrew]
    exact ((integrable_mul_gaussian (l / 2)).sub (integrable_mul_gaussian (-(l / 2)))).const_mul _
  refine ⟨?_, hf_int.integrableOn, ?_⟩
  · intro x hx
    unfold f
    have hsinh : 0 ≤ sinh (2 * l * x) := by
      rw [Real.sinh_eq]
      have hpos : 0 ≤ 2 * l * x := by positivity
      have hle : exp (-(2 * l * x)) ≤ exp (2 * l * x) := Real.exp_le_exp.mpr (by linarith)
      linarith
    positivity
  · -- f l is an even function, so ∫_{x > 0} f l x = (1/2) * ∫_{x : ℝ} f l x!
    have heven : ∀ x : ℝ, f l (-x) = f l x := by
      intro x
      unfold f
      rw [show 2 * l * (-x) = -(2 * l * x) by ring, Real.sinh_neg]
      ring_nf
    have hwhole : ∫ x : ℝ, f l x = 2 := by
      have hrew : f l = fun x => (2 * √2 / (l * √π)) *
          (x * exp (-2 * (x - l / 2) ^ 2) - x * exp (-2 * (x - (-(l / 2))) ^ 2)) := by
        ext x; rw [f_eq_diff]; ring_nf
      rw [hrew, integral_const_mul,
        integral_sub (integrable_mul_gaussian (l / 2)) (integrable_mul_gaussian (-(l / 2))),
        integral_mul_gaussian (l / 2), integral_mul_gaussian (-(l / 2))]
      rw [Real.sqrt_div (le_of_lt Real.pi_pos)]
      have hl_ne : l ≠ 0 := ne_of_gt hl
      have hpi_ne : √π ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
      have h2_ne : √2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr two_pos)
      field_simp [hl_ne, hpi_ne, h2_ne]
      ring
    -- Split ∫ ℝ = ∫ Iio 0 + ∫ Ioi 0 (since {0} has measure 0)
    have hsplit : ∫ x : ℝ, f l x =
        (∫ x in Set.Iio (0 : ℝ), f l x) + ∫ x in Set.Ioi (0 : ℝ), f l x := by
      have hunion : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
        ext x
        simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff,
          Set.mem_singleton_iff]
        exact ne_iff_lt_or_gt.symm
      have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
        Set.disjoint_left.mpr fun x h1 h2 => lt_asymm (Set.mem_Iio.mp h1) (Set.mem_Ioi.mp h2)
      rw [← setIntegral_union hdisj measurableSet_Ioi hf_int.integrableOn hf_int.integrableOn,
        hunion]
      have hae : (volume.restrict ({0} : Set ℝ)ᶜ) = volume := by
        rw [Measure.restrict_eq_self_of_ae_mem]
        simp [ae_iff]
      rw [hae]
    have hsym : ∫ x in Set.Iio (0 : ℝ), f l x = ∫ x in Set.Ioi (0 : ℝ), f l x := by
      have h := integral_comp_neg_Ioi (0 : ℝ) (f l)
      simp only [neg_zero, heven] at h
      have hiic : ∫ x in Set.Iic (0 : ℝ), f l x = ∫ x in Set.Iio (0 : ℝ), f l x := by
        rw [MeasureTheory.integral_Iic_eq_integral_Iio]
      rw [← hiic]
      exact h.symm
    linarith

end OMA.P_mo_125500

theorem OMA.solution : type_of% @OMA.S_mo_125500.main :=
  OMA.P_mo_125500.solution

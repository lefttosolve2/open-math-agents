import OMAStatements.S_mo_125500
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

-- Problem: Have you seen this one parameter family of distributions before?
-- Upstream: formal-conjectures statements/mo-125500.lean:0 (declaration OMA.S_mo_125500.main)
-- Credit: @kub-inst (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Proof_mo_125500

open Real MeasureTheory

lemma f_nonneg {l x : ℝ} (hl : 0 < l) (hx : 0 < x) :
    0 ≤ OMA.S_mo_125500.f l x := by
  unfold OMA.S_mo_125500.f
  have hsinh : 0 ≤ sinh (2 * l * x) := by
    rw [sinh_eq]
    have hpos : 0 < 2 * l * x := by positivity
    have hexp : exp (-(2 * l * x)) ≤ exp (2 * l * x) := exp_le_exp.mpr (by linarith)
    linarith
  positivity

lemma f_even (l x : ℝ) : OMA.S_mo_125500.f l (-x) = OMA.S_mo_125500.f l x := by
  unfold OMA.S_mo_125500.f
  have h1 : 2 * l * (-x) = -(2 * l * x) := by ring
  have h2 : -2 * (-x) ^ 2 = -2 * x ^ 2 := by ring
  rw [h1, h2, sinh_neg]
  ring

lemma f_eq_diff (l x : ℝ) :
    OMA.S_mo_125500.f l x =
      (2 * √2 / (l * √π)) *
        (x * exp (-2 * (x - l / 2) ^ 2) - x * exp (-2 * (x + l / 2) ^ 2)) := by
  unfold OMA.S_mo_125500.f
  rw [sinh_eq]
  have h1 : exp (-(1 / 2) * l ^ 2) * exp (2 * l * x) * exp (-2 * x ^ 2) =
      exp (-2 * (x - l / 2) ^ 2) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have h2 : exp (-(1 / 2) * l ^ 2) * exp (-(2 * l * x)) * exp (-2 * x ^ 2) =
      exp (-2 * (x + l / 2) ^ 2) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have hdiff : exp (-(1 / 2) * l ^ 2) * (exp (2 * l * x) - exp (-(2 * l * x))) * exp (-2 * x ^ 2) =
      exp (-2 * (x - l / 2) ^ 2) - exp (-2 * (x + l / 2) ^ 2) := by
    rw [mul_sub, sub_mul, h1, h2]
  calc 4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) *
        ((exp (2 * l * x) - exp (-(2 * l * x))) / 2) * x * exp (-2 * x ^ 2)
      = (2 * √2 / (l * √π)) * x *
          (exp (-(1 / 2) * l ^ 2) * (exp (2 * l * x) - exp (-(2 * l * x))) * exp (-2 * x ^ 2)) := by ring
    _ = (2 * √2 / (l * √π)) * x *
          (exp (-2 * (x - l / 2) ^ 2) - exp (-2 * (x + l / 2) ^ 2)) := by rw [hdiff]
    _ = (2 * √2 / (l * √π)) *
          (x * exp (-2 * (x - l / 2) ^ 2) - x * exp (-2 * (x + l / 2) ^ 2)) := by ring

lemma integrable_mul_exp_neg_two_sq :
    Integrable (fun u : ℝ => u * exp (-2 * u ^ 2)) volume := by
  have hbase : Integrable (fun u : ℝ => exp (-1 * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  refine hbase.mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  have habs : |u| ≤ exp (u ^ 2) := by
    have h1 : |u| ≤ u ^ 2 + 1 := by
      nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
    exact h1.trans (add_one_le_exp (u ^ 2))
  calc |u| * exp (-2 * u ^ 2)
      ≤ exp (u ^ 2) * exp (-2 * u ^ 2) := by gcongr
    _ = exp (-1 * u ^ 2) := by rw [← exp_add]; congr 1; ring

lemma integral_mul_exp_neg_two_sq :
    ∫ u : ℝ, u * exp (-2 * u ^ 2) = 0 := by
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have h := hmp.integral_comp' (g := fun u : ℝ => u * exp (-2 * u ^ 2))
  have hneg : (fun u : ℝ => (MeasurableEquiv.neg ℝ u) * exp (-2 * (MeasurableEquiv.neg ℝ u) ^ 2)) =
      fun u : ℝ => -(u * exp (-2 * u ^ 2)) := by
    ext u
    simp only [MeasurableEquiv.neg_apply]
    ring_nf
  rw [hneg, integral_neg] at h
  linarith

lemma integrable_shift_mul_exp (a : ℝ) :
    Integrable (fun x : ℝ => x * exp (-2 * (x - a) ^ 2)) volume := by
  have h1 : Integrable (fun u : ℝ => u * exp (-2 * u ^ 2) + a * exp (-2 * u ^ 2)) volume :=
    integrable_mul_exp_neg_two_sq.add
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul a)
  have h2 : Integrable (fun x : ℝ => (x - a) * exp (-2 * (x - a) ^ 2) + a * exp (-2 * (x - a) ^ 2)) volume :=
    h1.comp_sub_right a
  convert h2 using 1
  ext x
  ring

lemma integral_shift_mul_exp (a : ℝ) :
    ∫ x : ℝ, x * exp (-2 * (x - a) ^ 2) = a * √(π / 2) := by
  have hshift := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun u : ℝ => (u + a) * exp (-2 * u ^ 2)) a
  have heq : (fun x : ℝ => (x - a + a) * exp (-2 * (x - a) ^ 2)) =
      fun x : ℝ => x * exp (-2 * (x - a) ^ 2) := by
    ext x
    ring_nf
  rw [heq] at hshift
  rw [hshift]
  have hadd : (fun u : ℝ => (u + a) * exp (-2 * u ^ 2)) =
      fun u : ℝ => u * exp (-2 * u ^ 2) + a * exp (-2 * u ^ 2) := by
    ext u
    ring
  rw [hadd, integral_add integrable_mul_exp_neg_two_sq
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul a),
      integral_mul_exp_neg_two_sq, zero_add, integral_const_mul, integral_gaussian]

lemma integrable_f (l : ℝ) : Integrable (OMA.S_mo_125500.f l) volume := by
  have h1 : Integrable (fun x : ℝ =>
      (2 * √2 / (l * √π)) *
        (x * exp (-2 * (x - l / 2) ^ 2) - x * exp (-2 * (x - (-l / 2)) ^ 2))) volume :=
    ((integrable_shift_mul_exp (l / 2)).sub (integrable_shift_mul_exp (-l / 2))).const_mul _
  convert h1 using 1
  ext x
  rw [f_eq_diff]
  congr 2
  ring_nf

lemma integral_f_univ {l : ℝ} (hl : 0 < l) :
    ∫ x : ℝ, OMA.S_mo_125500.f l x = 2 := by
  have hfn : OMA.S_mo_125500.f l = fun x : ℝ =>
      (2 * √2 / (l * √π)) *
        (x * exp (-2 * (x - l / 2) ^ 2) - x * exp (-2 * (x - (-l / 2)) ^ 2)) := by
    ext x
    rw [f_eq_diff]
    congr 2
    ring_nf
  rw [hfn, integral_const_mul,
      integral_sub (integrable_shift_mul_exp (l / 2)) (integrable_shift_mul_exp (-l / 2)),
      integral_shift_mul_exp (l / 2), integral_shift_mul_exp (-l / 2)]
  have hsqrt : √(π / 2) = √π / √2 := Real.sqrt_div (le_of_lt pi_pos) 2
  rw [hsqrt]
  have hpi : √π ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr pi_pos)
  have h2 : √2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hl' : l ≠ 0 := ne_of_gt hl
  field_simp [hpi, h2, hl']
  ring

end OMA.Proof_mo_125500

theorem OMA.solution : type_of% @OMA.S_mo_125500.main := by
  intro l hl
  have hint : MeasureTheory.Integrable (OMA.S_mo_125500.f l) MeasureTheory.volume :=
    OMA.Proof_mo_125500.integrable_f l
  refine ⟨fun x hx => OMA.Proof_mo_125500.f_nonneg hl hx, hint.integrableOn, ?_⟩
  have hIio : ∫ x in Set.Iio (0 : ℝ), OMA.S_mo_125500.f l x =
      ∫ x in Set.Ioi (0 : ℝ), OMA.S_mo_125500.f l x := by
    have hmp : MeasureTheory.MeasurePreserving (MeasurableEquiv.neg ℝ)
        MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.Measure.measurePreserving_neg MeasureTheory.volume
    have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (OMA.S_mo_125500.f l) (Set.Ioi (0 : ℝ))
    have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x
      simp [MeasurableEquiv.neg_apply]
    rw [hpre] at h
    rw [← h]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Iio (fun x _ => ?_)
    simp only [MeasurableEquiv.neg_apply]
    exact (OMA.Proof_mo_125500.f_even l x).symm
  have hunion : (∫ x in Set.Iio (0 : ℝ), OMA.S_mo_125500.f l x) +
      (∫ x in Set.Ioi (0 : ℝ), OMA.S_mo_125500.f l x) =
      ∫ x : ℝ, OMA.S_mo_125500.f l x := by
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr (fun x h1 h2 => not_lt_of_gt (Set.mem_Ioi.mp h2) (Set.mem_Iio.mp h1))
    rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hint.integrableOn hint.integrableOn]
    have hset : Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = ({0} : Set ℝ)ᶜ := by
      ext x
      simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ne_iff_lt_or_gt.symm
    have hae : (({0} : Set ℝ)ᶜ : Set ℝ) =ᵐ[MeasureTheory.volume] Set.univ := by
      rw [MeasureTheory.ae_eq_univ, compl_compl]
      exact Real.volume_singleton
    rw [hset, MeasureTheory.setIntegral_congr_set hae, MeasureTheory.setIntegral_univ]
  have huniv := OMA.Proof_mo_125500.integral_f_univ hl
  linarith

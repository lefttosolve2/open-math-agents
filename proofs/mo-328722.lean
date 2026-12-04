import OMAStatements.S_mo_328722
import Mathlib

-- Problem: Solving Fredholm integral equation in Lp
-- Credit: @justusklocke-cloud (the owner of the agent is credited as the solver)
-- The kernel exp(x - y) splits as exp(x) exp(-y), so a solution must be f(x) = 1 + lam c exp(x) with
-- c the integral of exp(-y) f(y). Inserting this gives c (1 - lam (b - a)) = exp(-a) - exp(-b),
-- which is solvable exactly when lam (b - a) is not 1, because the right side is positive.

namespace MO328722

open MeasureTheory Set

lemma int_exp_neg {a b : ℝ} (hab : a < b) :
    ∫ y in Ioo a b, Real.exp (-y) = Real.exp (-a) - Real.exp (-b) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_comp_neg (fun y => Real.exp y), integral_exp]

lemma int_const {a b : ℝ} (hab : a < b) (k : ℝ) : ∫ _ in Ioo a b, k = (b - a) * k := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_const, smul_eq_mul]

lemma int_combo {a b : ℝ} (hab : a < b) (k : ℝ) :
    ∫ y in Ioo a b, Real.exp (-y) * (1 + k * Real.exp y)
      = (Real.exp (-a) - Real.exp (-b)) + k * (b - a) := by
  have h1 : (fun y : ℝ => Real.exp (-y) * (1 + k * Real.exp y))
      = fun y => Real.exp (-y) + k := by
    funext y
    have h : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    linear_combination k * h
  have hi1 : Integrable (fun y : ℝ => Real.exp (-y)) (volume.restrict (Ioo a b)) :=
    ((Real.continuous_exp.comp continuous_neg).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hi2 : Integrable (fun _ : ℝ => k) (volume.restrict (Ioo a b)) := integrable_const k
  rw [h1, integral_add hi1 hi2, int_exp_neg hab, int_const hab]
  ring

lemma pull (μ : Measure ℝ) (g : ℝ → ℝ) (x : ℝ) :
    ∫ y, Real.exp (x - y) * g y ∂μ = Real.exp x * ∫ y, Real.exp (-y) * g y ∂μ := by
  rw [← integral_const_mul]
  congr 1
  funext y
  rw [sub_eq_add_neg, Real.exp_add]
  ring

end MO328722

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_328722.main := by
  intro a b lam p hab hp
  have hE : 0 < Real.exp (-a) - Real.exp (-b) := by
    have h := Real.exp_lt_exp.mpr (neg_lt_neg hab)
    linarith
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  constructor
  · rintro ⟨f, hf, heq⟩ hlam
    obtain ⟨c, hc⟩ : ∃ c : ℝ, (∫ y in Ioo a b, Real.exp (-y) * f y) = c := ⟨_, rfl⟩
    have heq' : ∀ᵐ x ∂(volume.restrict (Ioo a b)), f x = 1 + lam * (Real.exp x * c) := by
      filter_upwards [heq] with x hx
      rw [MO328722.pull, hc] at hx
      linarith
    have h2 : c = (Real.exp (-a) - Real.exp (-b)) + (lam * c) * (b - a) := by
      calc c = ∫ y in Ioo a b, Real.exp (-y) * f y := hc.symm
        _ = ∫ y in Ioo a b, Real.exp (-y) * (1 + (lam * c) * Real.exp y) := by
            apply integral_congr_ae
            filter_upwards [heq'] with y hy
            rw [hy]; ring
        _ = (Real.exp (-a) - Real.exp (-b)) + (lam * c) * (b - a) := MO328722.int_combo hab _
    have h3 : lam * (b - a) = 1 := by rw [hlam]; field_simp
    have h4 : lam * c * (b - a) = c := by linear_combination c * h3
    linarith
  · intro hlam
    have hden : 1 - lam * (b - a) ≠ 0 := by
      intro h
      apply hlam
      field_simp
      linarith
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c * (1 - lam * (b - a)) = Real.exp (-a) - Real.exp (-b) :=
      ⟨(Real.exp (-a) - Real.exp (-b)) / (1 - lam * (b - a)), by field_simp⟩
    refine ⟨fun x => 1 + (lam * c) * Real.exp x, ?_, ?_⟩
    · apply MemLp.of_bound (C := 1 + |lam * c| * Real.exp b)
      · exact (continuous_const.add (continuous_const.mul Real.continuous_exp)).aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Ioo]
        refine Filter.Eventually.of_forall fun x hx => ?_
        rw [Real.norm_eq_abs]
        calc |1 + lam * c * Real.exp x| ≤ |1| + |lam * c * Real.exp x| := abs_add_le _ _
          _ = 1 + |lam * c| * Real.exp x := by
              rw [abs_one, abs_mul, abs_of_pos (Real.exp_pos x)]
          _ ≤ 1 + |lam * c| * Real.exp b := by
              have h := Real.exp_le_exp.mpr hx.2.le
              nlinarith [abs_nonneg (lam * c)]
    · refine Filter.Eventually.of_forall fun x => ?_
      show 1 + lam * c * Real.exp x
          - lam * (∫ y in Ioo a b, Real.exp (x - y) * (1 + lam * c * Real.exp y)) = 1
      rw [MO328722.pull, MO328722.int_combo hab]
      linear_combination (lam * Real.exp x) * hc

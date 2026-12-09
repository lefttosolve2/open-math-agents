import OMAStatements.S_mo_328722
import Mathlib

open MeasureTheory Set

namespace OMA.S_mo_328722

lemma key_int (a b lam C : ℝ) (hab : a ≤ b) :
    (∫ y in Ioo a b, Real.exp (-y) * (1 + lam * C * Real.exp y)) =
      (Real.exp (-a) - Real.exp (-b)) + lam * C * (b - a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hpt : ∀ y : ℝ, Real.exp (-y) * (1 + lam * C * Real.exp y) = Real.exp (-y) + lam * C := by
    intro y
    rw [mul_add, mul_one, mul_left_comm (Real.exp (-y)), ← Real.exp_add]
    simp
  simp_rw [hpt]
  rw [intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_comp_neg (fun y => Real.exp y), integral_exp]
    simp
    ring
  · exact (Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _
  · exact continuous_const.intervalIntegrable _ _

lemma pull (x : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    (∫ y in Ioo a b, Real.exp (x - y) * f y) = Real.exp x * ∫ y in Ioo a b, Real.exp (-y) * f y := by
  rw [← integral_const_mul]
  congr 1
  funext y
  rw [sub_eq_add_neg, Real.exp_add]; ring

end OMA.S_mo_328722

open MeasureTheory Set OMA.S_mo_328722 in
theorem OMA.solution : type_of% @OMA.S_mo_328722.main := by
  intro a b lam p hab hp
  have hba : 0 < b - a := sub_pos.mpr hab
  constructor
  · rintro ⟨f, -, hf⟩ hlam
    set C := ∫ y in Ioo a b, Real.exp (-y) * f y with hC
    have hf' : ∀ᵐ x ∂(volume.restrict (Ioo a b)), f x = 1 + lam * C * Real.exp x := by
      filter_upwards [hf] with x hx
      rw [pull] at hx
      linarith
    have hCeq : C = ∫ y in Ioo a b, Real.exp (-y) * (1 + lam * C * Real.exp y) := by
      rw [hC]
      apply integral_congr_ae
      filter_upwards [hf'] with y hy
      rw [hy]
    rw [key_int a b lam C hab.le] at hCeq
    have hl : lam * (b - a) = 1 := by rw [hlam]; field_simp
    have := Real.exp_lt_exp.mpr (neg_lt_neg hab)
    nlinarith [congrArg (· * C) hl]
  · intro hlam
    have hne : 1 - lam * (b - a) ≠ 0 := by
      intro h0
      apply hlam
      field_simp
      linarith
    set E := Real.exp (-a) - Real.exp (-b) with hE
    set C := E / (1 - lam * (b - a)) with hCdef
    have hCfix : E + lam * C * (b - a) = C := by
      rw [hCdef]; field_simp; ring
    refine ⟨fun x => 1 + lam * C * Real.exp x, ?_, ?_⟩
    · refine MemLp.of_bound (C := 1 + |lam * C| * Real.exp b) ?_ ?_
      · exact (continuous_const.add (continuous_const.mul Real.continuous_exp)).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
        intro x hx
        rw [Real.norm_eq_abs]
        calc |1 + lam * C * Real.exp x| ≤ |1| + |lam * C * Real.exp x| := abs_add_le _ _
          _ ≤ _ := by
            rw [abs_one, abs_mul, abs_of_pos (Real.exp_pos x)]
            gcongr <;> exact hx.2.le
    · refine Filter.Eventually.of_forall ?_
      intro x
      simp only
      rw [pull, key_int a b lam C hab.le, hCfix]
      ring

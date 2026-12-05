import OMAStatements.S_mo_328722
import Mathlib

namespace OMA.D328722

open MeasureTheory Set

lemma kernel_eq (a b x : ℝ) (f : ℝ → ℝ) :
    (∫ y in Ioo a b, Real.exp (x - y) * f y) =
      Real.exp x * ∫ y in Ioo a b, Real.exp (-y) * f y := by
  rw [← integral_const_mul]
  congr 1
  funext y
  rw [sub_eq_add_neg, Real.exp_add]
  ring

lemma inner_eq (a b lam c : ℝ) (hab : a < b) :
    (∫ y in Ioo a b, Real.exp (-y) * (1 + lam * Real.exp y * c)) =
      (∫ y in Ioo a b, Real.exp (-y)) + lam * c * (b - a) := by
  have h1 : (fun y => Real.exp (-y) * (1 + lam * Real.exp y * c)) =
      fun y => Real.exp (-y) + lam * c := by
    funext y
    have : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    linear_combination (lam * c) * this
  rw [h1, integral_add]
  · simp [Real.volume_Ioo, hab.le, mul_comm]
  · exact (Real.continuous_exp.comp continuous_neg).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact integrableOn_const (by simp [Real.volume_Ioo]) (by simpa using ENNReal.mul_ne_top enorm_ne_top enorm_ne_top)

theorem key_main : ∀ (a b lam : ℝ) (p : ENNReal), a < b → 1 ≤ p →
    ((∃ f : ℝ → ℝ, MemLp f p (volume.restrict (Ioo a b)) ∧
      ∀ᵐ x ∂(volume.restrict (Ioo a b)),
        f x - lam * (∫ y in Ioo a b, Real.exp (x - y) * f y) = 1) ↔
    lam ≠ 1 / (b - a)) := by
  intro a b lam p hab hp
  have hba : 0 < b - a := sub_pos.mpr hab
  haveI : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  haveI : NeZero (volume.restrict (Ioo a b)) :=
    ⟨by rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]; simp [hab]⟩
  have hKint : Integrable (fun y => Real.exp (-y)) (volume.restrict (Ioo a b)) :=
    (Real.continuous_exp.comp continuous_neg).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hK : 0 < ∫ y in Ioo a b, Real.exp (-y) := integral_exp_pos hKint
  set K := ∫ y in Ioo a b, Real.exp (-y) with hKdef
  constructor
  · rintro ⟨f, hf, heq⟩ hlam
    set c := ∫ y in Ioo a b, Real.exp (-y) * f y with hc
    have hfx : ∀ᵐ x ∂(volume.restrict (Ioo a b)), f x = 1 + lam * Real.exp x * c := by
      filter_upwards [heq] with x hx
      rw [kernel_eq] at hx
      linarith
    have hc2 : c = K + lam * c * (b - a) := by
      rw [hc, ← inner_eq a b lam c hab]
      apply integral_congr_ae
      filter_upwards [hfx] with x hx
      rw [hx]
    rw [hlam] at hc2
    field_simp at hc2
    linarith
  · intro hlam
    have hden : 1 - lam * (b - a) ≠ 0 := by
      intro h
      apply hlam
      field_simp
      linarith
    set c := K / (1 - lam * (b - a)) with hc
    have hcK : c = K + lam * c * (b - a) := by
      rw [hc]; field_simp; ring
    refine ⟨fun x => 1 + lam * Real.exp x * c, ?_, ?_⟩
    · apply MemLp.of_bound (by fun_prop : Continuous fun x => 1 + lam * Real.exp x * c).aestronglyMeasurable
        (1 + |lam| * Real.exp b * |c|)
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun x hx => ?_)
      rw [Real.norm_eq_abs]
      calc |1 + lam * Real.exp x * c| ≤ |1| + |lam * Real.exp x * c| := abs_add_le _ _
        _ = 1 + |lam| * Real.exp x * |c| := by
          rw [abs_one, abs_mul, abs_mul, abs_of_pos (Real.exp_pos x)]
        _ ≤ 1 + |lam| * Real.exp b * |c| := by
          gcongr
          exact hx.2.le
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [kernel_eq, inner_eq a b lam c hab, ← hKdef, ← hcK]
      ring

end OMA.D328722

theorem OMA.solution : type_of% @OMA.S_mo_328722.main := OMA.D328722.key_main

import OMAStatements.S_mo_328722
import Mathlib

open MeasureTheory Set

theorem OMA.key1 (a b x : ℝ) (g : ℝ → ℝ) :
    ∫ y in Ioo a b, Real.exp (x - y) * g y =
      Real.exp x * ∫ y in Ioo a b, Real.exp (-y) * g y := by
  rw [← integral_const_mul]
  congr 1 with y
  rw [sub_eq_add_neg, Real.exp_add, mul_assoc]

theorem OMA.hI (a b : ℝ) : IntegrableOn (fun y : ℝ => Real.exp (-y)) (Ioo a b) :=
  ((Real.continuous_exp.comp continuous_neg).integrableOn_Icc).mono_set Ioo_subset_Icc_self

theorem OMA.key2 (a b d : ℝ) (hab : a < b) :
    ∫ y in Ioo a b, Real.exp (-y) * (1 + d * Real.exp y) =
      (∫ y in Ioo a b, Real.exp (-y)) + d * (b - a) := by
  have h1 : ∀ y : ℝ, Real.exp (-y) * (1 + d * Real.exp y) = Real.exp (-y) + d := by
    intro y
    have h : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    linear_combination d * h
  simp_rw [h1]
  rw [integral_add (OMA.hI a b) (integrable_const d), setIntegral_const,
    Real.volume_real_Ioo_of_le hab.le, smul_eq_mul, mul_comm d]

theorem OMA.Epos (a b : ℝ) (hab : a < b) : 0 < ∫ y in Ioo a b, Real.exp (-y) := by
  have h1 : ∫ y in Ioo a b, Real.exp (-b) ≤ ∫ y in Ioo a b, Real.exp (-y) :=
    setIntegral_mono_on (integrable_const _) (OMA.hI a b) measurableSet_Ioo
      (fun y hy => Real.exp_le_exp.mpr (by linarith [hy.2]))
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul] at h1
  have h2 : 0 < (b - a) * Real.exp (-b) := mul_pos (by linarith) (Real.exp_pos _)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_328722.main := by
  intro a b lam p hab hp
  have hE := OMA.Epos a b hab
  have hba : b - a ≠ 0 := by
    intro h; linarith
  constructor
  · rintro ⟨f, -, hae⟩ hlam
    simp_rw [OMA.key1] at hae
    set c := ∫ y in Ioo a b, Real.exp (-y) * f y with hc
    have hf : ∀ᵐ y ∂(volume.restrict (Ioo a b)),
        Real.exp (-y) * f y = Real.exp (-y) * (1 + (lam * c) * Real.exp y) := by
      filter_upwards [hae] with y hy
      have h3 : f y = 1 + lam * c * Real.exp y := by linear_combination hy
      rw [h3]
    have h2 : c = (∫ y in Ioo a b, Real.exp (-y)) + lam * c * (b - a) :=
      (integral_congr_ae hf).trans (OMA.key2 a b (lam * c) hab)
    rw [hlam] at h2
    have h4 : 1 / (b - a) * c * (b - a) = c := by field_simp
    linarith
  · intro hlam
    have hne : 1 - lam * (b - a) ≠ 0 := by
      intro h0
      apply hlam
      field_simp
      linarith
    have hc' : (∫ y in Ioo a b, Real.exp (-y)) / (1 - lam * (b - a)) * (1 - lam * (b - a)) =
        ∫ y in Ioo a b, Real.exp (-y) := div_mul_cancel₀ _ hne
    generalize (∫ y in Ioo a b, Real.exp (-y)) / (1 - lam * (b - a)) = c at hc'
    refine ⟨fun x => 1 + lam * c * Real.exp x, ?_, Filter.Eventually.of_forall (fun x => ?_)⟩
    · have hcont : Continuous (fun x : ℝ => 1 + lam * c * Real.exp x) := by fun_prop
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
        hcont.continuousOn
      exact MemLp.of_bound hcont.aestronglyMeasurable B
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => hB x (Ioo_subset_Icc_self hx))
    · rw [OMA.key1, OMA.key2 a b (lam * c) hab]
      linear_combination (lam * Real.exp x) * hc'

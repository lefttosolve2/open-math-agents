import OMAStatements.S_mo_328722

/-!
# Proof for `mo-328722`

For `a < b` and `1 ≤ p ≤ ∞` on `μ = volume.restrict (Ioo a b)`:
- `(→)`: Any `f ∈ L^p(a, b)` belongs to `L^1(a, b)` since `μ` is finite and `1 ≤ p`. Setting
  `c = ∫ y in Ioo a b, exp(-y) * f y` gives `f x = 1 + lam * c * exp x` a.e. Multiplying by
  `exp(-x)` and integrating over `Ioo a b` yields `c = (exp(-a) - exp(-b)) + lam * (b - a) * c`,
  which contradicts `a < b` when `lam = 1 / (b - a)`.
- `(←)`: When `lam ≠ 1 / (b - a)`, `f x = 1 + α * exp x` with
  `α = lam * (exp(-a) - exp(-b)) / (1 - lam * (b - a))` is continuous and bounded on `(a, b)`,
  hence in `L^p(a, b)`, and satisfies the integral equation everywhere on `ℝ`.
-/

namespace OMA.P_mo_328722

open MeasureTheory Set

private lemma integral_Ioo_exp_neg {a b : ℝ} (hab : a < b) :
    ∫ y in Ioo a b, Real.exp (-y) = Real.exp (-a) - Real.exp (-b) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have hderiv : ∀ y ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-y)) y := fun y _ => by
    have hd := ((hasDerivAt_neg y).exp).fun_neg
    have heq : -(Real.exp (-y) * -1) = Real.exp (-y) := by ring
    rwa [heq] at hd
  have hint : IntervalIntegrable (fun x : ℝ => Real.exp (-x)) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integral_Ioo_const {a b : ℝ} (hab : a < b) (c : ℝ) :
    ∫ _y in Ioo a b, c = (b - a) * c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_pos.mpr hab).le]

theorem solution_proof : type_of% @OMA.S_mo_328722.main := by
  intro a b lam p hab hp
  let μ := volume.restrict (Ioo a b)
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  constructor
  · rintro ⟨f, hf_mem, hae⟩ hlam
    have hf_int : Integrable f μ := hf_mem.integrable hp
    have hexpf_int : Integrable (fun y => Real.exp (-y) * f y) μ := by
      refine (hf_int.norm.const_mul (Real.exp (-a))).mono' ?_ ?_
      · exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf_int.aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg (f y))
        linarith [hy.1]
    let c : ℝ := ∫ y in Ioo a b, Real.exp (-y) * f y
    have hae_eq : ∀ᵐ x ∂μ, f x = 1 + lam * c * Real.exp x := by
      filter_upwards [hae] with x hx
      have hpull : (∫ y in Ioo a b, Real.exp (x - y) * f y) = Real.exp x * c := by
        have hrew : (fun y => Real.exp (x - y) * f y) =
            fun y => Real.exp x * (Real.exp (-y) * f y) := by
          ext y
          rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
        rw [hrew, integral_const_mul]
      rw [hpull] at hx
      linarith
    have hae_mul : ∀ᵐ x ∂μ, Real.exp (-x) * f x = Real.exp (-x) + lam * c := by
      filter_upwards [hae_eq] with x hx
      calc
        Real.exp (-x) * f x = Real.exp (-x) * (1 + lam * c * Real.exp x) := by rw [hx]
        _ = Real.exp (-x) + lam * c * (Real.exp (-x) * Real.exp x) := by ring
        _ = Real.exp (-x) + lam * c := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hc_eq : c = (Real.exp (-a) - Real.exp (-b)) + lam * c * (b - a) := by
      have hint_exp : Integrable (fun x : ℝ => Real.exp (-x)) μ :=
        (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      calc
        c = ∫ x in Ioo a b, Real.exp (-x) * f x := rfl
        _ = ∫ x in Ioo a b, (Real.exp (-x) + lam * c) := integral_congr_ae hae_mul
        _ = (∫ x in Ioo a b, Real.exp (-x)) + ∫ _x in Ioo a b, lam * c :=
          integral_add hint_exp (integrable_const _)
        _ = (Real.exp (-a) - Real.exp (-b)) + (b - a) * (lam * c) := by
          rw [integral_Ioo_exp_neg hab, integral_Ioo_const hab]
        _ = (Real.exp (-a) - Real.exp (-b)) + lam * c * (b - a) := by ring
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have hsimp : 1 / (b - a) * c * (b - a) = c := by field_simp [hba]
    rw [hlam, hsimp] at hc_eq
    have hexp_eq : Real.exp (-a) = Real.exp (-b) := by linarith
    have hlt : -b < -a := by linarith
    exact (Real.exp_strictMono hlt).ne' hexp_eq
  · intro hlam
    have hden : 1 - lam * (b - a) ≠ 0 := by
      intro h0
      apply hlam
      have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      field_simp [hba]
      linarith
    let α : ℝ := lam * (Real.exp (-a) - Real.exp (-b)) / (1 - lam * (b - a))
    let f : ℝ → ℝ := fun x => 1 + α * Real.exp x
    refine ⟨f, ?_, ?_⟩
    · refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
        (1 + |α| * Real.exp b) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs]
      calc
        |1 + α * Real.exp x| ≤ |1| + |α * Real.exp x| := abs_add_le _ _
        _ = 1 + |α| * Real.exp x := by rw [abs_one, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ 1 + |α| * Real.exp b := by
          gcongr
          exact hx.2.le
    · filter_upwards with x
      have hrew : (fun y => Real.exp (x - y) * f y) =
          fun y => Real.exp x * (Real.exp (-y) + α) := by
        ext y
        dsimp [f]
        calc
          Real.exp (x - y) * (1 + α * Real.exp y)
              = Real.exp x * Real.exp (-y) * (1 + α * Real.exp y) := by
            rw [sub_eq_add_neg, Real.exp_add]
          _ = Real.exp x * (Real.exp (-y) + α * (Real.exp (-y) * Real.exp y)) := by ring
          _ = Real.exp x * (Real.exp (-y) + α) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hint_exp : Integrable (fun y : ℝ => Real.exp (-y)) μ :=
        (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [hrew, integral_const_mul, integral_add hint_exp (integrable_const α),
        integral_Ioo_exp_neg hab, integral_Ioo_const hab]
      have hlam_eq : lam * ((Real.exp (-a) - Real.exp (-b)) + (b - a) * α) = α := by
        dsimp [α]
        field_simp [hden]
        ring
      dsimp [f]
      rw [mul_left_comm, hlam_eq]
      ring

end OMA.P_mo_328722

theorem OMA.solution : type_of% @OMA.S_mo_328722.main :=
  OMA.P_mo_328722.solution_proof

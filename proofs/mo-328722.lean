import OMAStatements.S_mo_328722

open MeasureTheory Filter Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_328722.main := by
  intro a b lam p hab _
  let μ := volume.restrict (Ioo a b)
  let B : ℝ := ∫ y, Real.exp (-y) ∂μ
  have hab' : 0 < b - a := sub_pos.mpr hab
  have hμ : μ univ = ENNReal.ofReal (b - a) := by simp [μ, Real.volume_Ioo]
  have : NeZero μ := ⟨by intro hz; rw [hz] at hμ; simp only [Measure.coe_zero, Pi.zero_apply] at hμ; exact (ENNReal.ofReal_ne_zero_iff.mpr hab') hμ.symm⟩
  have hi : Integrable (fun y : ℝ => Real.exp (-y)) μ :=
    ((Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hB : 0 < B := integral_exp_pos hi
  have hKernel (f : ℝ → ℝ) (x : ℝ) :
      (∫ y, Real.exp (x - y) * f y ∂μ) = Real.exp x * ∫ y, Real.exp (-y) * f y ∂μ := by
    simp_rw [sub_eq_add_neg, Real.exp_add, mul_assoc, integral_const_mul]
  have hMom (A : ℝ) :
      (∫ y, Real.exp (-y) * (1 + lam * Real.exp y * A) ∂μ) =
        B + (lam * A) * (b - a) := by
    have he (y : ℝ) : Real.exp (-y) * (1 + lam * Real.exp y * A) =
        Real.exp (-y) + lam * A := by
      have hprod : Real.exp (-y) * Real.exp y = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linear_combination (lam * A) * hprod
    simp_rw [he]
    rw [integral_add hi (integrable_const _), integral_const, measureReal_def, hμ,
      ENNReal.toReal_ofReal hab'.le, smul_eq_mul, mul_comm (b - a)]
  constructor
  · rintro ⟨f, _, hf⟩ hl
    let A : ℝ := ∫ y, Real.exp (-y) * f y ∂μ
    have hfa : f =ᵐ[μ] fun x => 1 + lam * Real.exp x * A := by
      filter_upwards [hf] with x hx
      change f x - lam * (∫ y, Real.exp (x - y) * f y ∂μ) = 1 at hx
      rw [hKernel] at hx
      change f x - lam * (Real.exp x * A) = 1 at hx
      linarith
    have hA : A = B + (lam * A) * (b - a) :=
      (integral_congr_ae (hfa.mono fun x hx => congrArg (fun t => Real.exp (-x) * t) hx)).trans (hMom A)
    have hL : lam * (b - a) = 1 := by rw [hl, div_mul_cancel₀ _ hab'.ne']
    nlinarith only [hA, hB, congrArg (fun t : ℝ => t * A) hL]
  · intro hl
    have hn : 1 - lam * (b - a) ≠ 0 := by
      intro he
      apply hl
      apply (eq_div_iff hab'.ne').mpr
      linarith
    let A := B / (1 - lam * (b - a))
    let f : ℝ → ℝ := fun x => 1 + lam * Real.exp x * A
    have hc : Continuous f := by unfold f; fun_prop
    refine ⟨f, ?_, ?_⟩
    · refine MemLp.of_bound hc.measurable.aestronglyMeasurable (1 + |lam| * |A| * Real.exp b) ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      change x ∈ Ioo a b at hx
      have he := Real.exp_le_exp.mpr hx.2.le
      rw [Real.norm_eq_abs]
      calc
        |f x| ≤ |(1 : ℝ)| + |lam * Real.exp x * A| := abs_add_le _ _
        _ = 1 + |lam| * |A| * Real.exp x := by rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos x), abs_one]; ring
        _ ≤ _ := by gcongr
    · refine Eventually.of_forall fun x => ?_
      change f x - lam * (∫ y, Real.exp (x - y) * f y ∂μ) = 1
      rw [hKernel, hMom A]
      have hA : A * (1 - lam * (b - a)) = B := div_mul_cancel₀ _ hn
      have hE : B + lam * A * (b - a) = A := by linarith
      rw [hE]
      dsimp [f]
      ring

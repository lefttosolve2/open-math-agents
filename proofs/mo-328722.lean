import OMAStatements.S_mo_328722

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_328722.main := by
  intro a b lam p hab hp
  have hLpos : 0 < b - a := by linarith
  have hint : IntegrableOn (fun y => Real.exp (-y)) (Ioo a b) :=
    (Real.continuous_exp.comp continuous_neg).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hconst : ∀ k : ℝ, IntegrableOn (fun _ : ℝ => k) (Ioo a b) := fun k =>
    (continuous_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hIval : ∫ y in Ioo a b, Real.exp (-y) = Real.exp (-a) - Real.exp (-b) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_comp_neg (fun y => Real.exp y), integral_exp]
  have hIpos : 0 < ∫ y in Ioo a b, Real.exp (-y) := by
    rw [hIval]
    have : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.2 (by linarith)
    linarith
  have hK : ∀ (g : ℝ → ℝ) (x : ℝ), ∫ y in Ioo a b, Real.exp (x - y) * g y =
      Real.exp x * ∫ y in Ioo a b, Real.exp (-y) * g y := by
    intro g x
    rw [← integral_const_mul]
    congr 1 with y
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  have hJ : ∀ c : ℝ, ∫ y in Ioo a b, Real.exp (-y) * (1 + lam * c * Real.exp y) =
      (∫ y in Ioo a b, Real.exp (-y)) + lam * c * (b - a) := by
    intro c
    have hfun : (fun y => Real.exp (-y) * (1 + lam * c * Real.exp y)) =
        fun y => Real.exp (-y) + lam * c := by
      funext y
      rw [Real.exp_neg]
      field_simp
    rw [hfun, integral_add hint (hconst _), setIntegral_const]
    simp only [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal hLpos.le, smul_eq_mul]
    ring
  constructor
  · rintro ⟨f, -, hf⟩ hlam
    have hfae : ∀ᵐ x ∂(volume.restrict (Ioo a b)),
        f x = 1 + lam * (∫ y in Ioo a b, Real.exp (-y) * f y) * Real.exp x := by
      filter_upwards [hf] with x hx
      rw [hK f x] at hx
      linear_combination hx
    have h2 : (∫ y in Ioo a b, Real.exp (-y) * f y) =
        (∫ y in Ioo a b, Real.exp (-y)) + lam * (∫ y in Ioo a b, Real.exp (-y) * f y) * (b - a) := by
      rw [← hJ]
      exact integral_congr_ae (by filter_upwards [hfae] with x hx; rw [hx])
    have hl : lam * (b - a) = 1 := by
      rw [hlam]
      field_simp
    have : (∫ y in Ioo a b, Real.exp (-y)) = 0 := by
      linear_combination -h2 - (∫ y in Ioo a b, Real.exp (-y) * f y) * hl
    linarith
  · intro hlam
    have hne : 1 - lam * (b - a) ≠ 0 := by
      intro h
      apply hlam
      rw [eq_div_iff hLpos.ne']
      linarith
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c * (1 - lam * (b - a)) = ∫ y in Ioo a b, Real.exp (-y) :=
      ⟨(∫ y in Ioo a b, Real.exp (-y)) / (1 - lam * (b - a)), div_mul_cancel₀ _ hne⟩
    refine ⟨fun x => 1 + lam * c * Real.exp x, ?_, ?_⟩
    · have hcont : Continuous (fun x => 1 + lam * c * Real.exp x) := by fun_prop
      refine MemLp.of_bound hcont.aestronglyMeasurable (1 + |lam * c| * Real.exp b) ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Filter.Eventually.of_forall (fun x hx => ?_)
      have hxb : Real.exp x ≤ Real.exp b := Real.exp_le_exp.2 hx.2.le
      calc ‖1 + lam * c * Real.exp x‖ ≤ ‖(1 : ℝ)‖ + ‖lam * c * Real.exp x‖ := norm_add_le _ _
        _ = 1 + |lam * c| * Real.exp x := by
          rw [norm_one, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos x)]
        _ ≤ 1 + |lam * c| * Real.exp b := by gcongr
    · refine Filter.Eventually.of_forall (fun x => ?_)
      have h1 := hK (fun y => 1 + lam * c * Real.exp y) x
      beta_reduce at h1 ⊢
      rw [h1, hJ c]
      linear_combination (lam * Real.exp x) * hc

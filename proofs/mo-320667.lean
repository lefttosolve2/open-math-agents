import OMAStatements.S_mo_320667
open MeasureTheory Set Real OMA.S_mo_320667
open scoped ENNReal

private noncomputable def kernel (a x t : ℝ) := (a * x) ^ 2 * (1 + (a * t)^2)⁻¹

private lemma square (a x y t : ℝ) (ht : 0 < t) :
    ((x - y) / t)^2 + (a*y)^2 = kernel a x t +
      ((1 + (a*t)^2)*y - x)^2 / (t^2 * (1 + (a*t)^2)) := by
  unfold kernel
  have hd : 0 < 1 + (a*t)^2 := by positivity
  field_simp
  ring

private lemma best (a x : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    (⨅ y : ℕ → ℝ, ∑' i, ENNReal.ofReal (((x i - y i) / t)^2 + (a i * y i)^2)) =
      ∑' i, ENNReal.ofReal (kernel (a i) (x i) t) := by
  apply le_antisymm
  · refine iInf_le_of_le (fun i => x i / (1 + (a i * t)^2)) ?_
    apply ENNReal.tsum_le_tsum
    intro i
    rw [square _ _ _ _ ht, mul_div_cancel₀ _ (show 1 + (a i * t)^2 ≠ 0 by positivity)]
    simp
  · refine le_iInf fun y => ENNReal.tsum_le_tsum fun i => ?_
    rw [square _ _ _ _ ht]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))

private lemma mode (a x : ℝ) (ha : 0 < a) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (kernel a x t)) =
      ENNReal.ofReal (π / 2) * ENNReal.ofReal (a * x ^ 2) := by
  have h : (∫ t : ℝ in Ioi 0, (1 + (a*t)^2)⁻¹) = a⁻¹ * (π / 2) := by
    refine (integral_comp_mul_left_Ioi (fun z : ℝ => (1 + z^2)⁻¹) 0 ha).trans ?_
    rw [mul_zero, smul_eq_mul, integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero]
  have hi : IntegrableOn (fun t : ℝ => (1 + (a*t)^2)⁻¹) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [h]; positivity)
  have hk : IntegrableOn (kernel a x) (Ioi 0) := hi.const_mul ((a*x)^2)
  rw [← ofReal_integral_eq_lintegral_ofReal hk
    (Filter.Eventually.of_forall (fun t => by unfold kernel; positivity))]
  unfold kernel
  rw [integral_const_mul, h, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_320667.main := by
  intro a x ha
  have eq : interp a x = ENNReal.ofReal (π / 2) * form a x := by
    unfold interp form
    calc
      _ = ∫⁻ t : ℝ in Ioi 0, ∑' i, ENNReal.ofReal (kernel (a i) (x i) t) :=
        setLIntegral_congr_fun measurableSet_Ioi (fun t ht => best a x ht)
      _ = _ := by
        rw [lintegral_tsum, ← ENNReal.tsum_mul_left]
        · exact tsum_congr fun i => mode _ _ (ha i)
        · intro i
          unfold kernel
          fun_prop
  refine ⟨eq, ?_⟩
  rw [eq, lt_top_iff_ne_top, ne_eq, ENNReal.mul_eq_top, lt_top_iff_ne_top]
  simp [ENNReal.ofReal_ne_top, (ENNReal.ofReal_pos.mpr (show 0 < π / 2 by positivity)).ne']

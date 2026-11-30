import OMAStatements.S_mo_419894

open OMA.S_mo_419894 Set MeasureTheory Filter

private theorem mem_right_sector {ε x y : ℝ} (hx : ε < x) (hε : 0 < ε) (hy : y ∈ Icc 0 x) :
    ε ≤ radius (x,y) ∧ 1 / (8 * x ^ 2) ≤ |kernel (x, y)| := by
  have hx0 := hε.trans hx
  have hs : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hrn : 0 ≤ radius (x,y) := Real.sqrt_nonneg _
  have hrs : radius (x,y) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hs
  have hxl : x ≤ radius (x,y) := by
    nlinarith [sq_nonneg y]
  have hxu : radius (x,y) ≤ 2 * x := by
    have hy2 : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hy.1 hy.2 2
    nlinarith
  refine ⟨hx.le.trans hxl, ?_⟩
  have hrp := hx0.trans_le hxl
  have cube : radius (x,y) ^ 3 ≤ (2*x)^3 := pow_le_pow_left₀ hrn hxu 3
  have he : 1 / (8 * x ^ 2) = x / (2*x)^3 := by
    field_simp
    ring
  change _ ≤ |x / radius (x,y) ^ 3|
  rw [abs_of_pos (div_pos hx0 (pow_pos hrp _)), he]
  exact div_le_div_of_nonneg_left hx0.le (pow_pos hrp _) cube

theorem OMA.solution : type_of% @OMA.S_mo_419894.main := by
  intro ε hε
  have hrc : Continuous radius := (continuous_fst.pow 2 |>.add (continuous_snd.pow 2)).sqrt
  have hrneg (z : ℝ × ℝ) : radius (-z) = radius z := by
    rcases z with ⟨x,y⟩
    change Real.sqrt ((-x) ^ 2 + (-y) ^ 2) = Real.sqrt (x ^ 2 + y ^ 2)
    congr 1
    ring
  have hkneg (z : ℝ × ℝ) : kernel (-z) = -(kernel z) := by
    unfold kernel
    rw [hrneg]
    exact neg_div _ _
  constructor
  · intro R
    let A : Set (ℝ × ℝ) := {z | ε ≤ radius z ∧ radius z ≤ R}
    change IntegrableOn kernel A ∧ ∫ z in A, kernel z = 0
    have hAc : IsClosed A :=
      (isClosed_le continuous_const hrc).inter (isClosed_le hrc continuous_const)
    have hK : IsCompact A := by
      apply (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc (-|R|) |R| ×ˢ Icc (-|R|) |R|)).of_isClosed_subset hAc
      rintro ⟨x,y⟩ hx
      have hsq : radius (x,y) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
      have hn : 0 ≤ radius (x,y) := Real.sqrt_nonneg _
      have hxb : |x| ≤ radius (x,y) := by nlinarith [sq_abs x, abs_nonneg x, sq_nonneg y]
      have hyb : |y| ≤ radius (x,y) := by nlinarith [sq_abs y, abs_nonneg y, sq_nonneg x]
      have hR : radius (x,y) ≤ |R| := hx.2.trans (le_abs_self R)
      exact ⟨abs_le.mp (hxb.trans hR), abs_le.mp (hyb.trans hR)⟩
    have hfc : ContinuousOn kernel A := continuous_fst.continuousOn.div
      (hrc.pow 3).continuousOn (fun z hz => pow_ne_zero _ (hε.trans_le hz.1).ne')
    refine ⟨hfc.integrableOn_compact hK, ?_⟩
    rw [← integral_indicator hAc.measurableSet]
    have hodd (z : ℝ × ℝ) : A.indicator kernel (-z) = -(A.indicator kernel z) := by
      have hmem : -z ∈ A ↔ z ∈ A := by
        change (ε ≤ radius (-z) ∧ radius (-z) ≤ R) ↔ (ε ≤ radius z ∧ radius z ≤ R)
        rw [hrneg]
      by_cases hz : z ∈ A
      · rw [indicator_of_mem (hmem.mpr hz), indicator_of_mem hz, hkneg]
      · rw [indicator_of_notMem (fun hn => hz (hmem.mp hn)), indicator_of_notMem hz, neg_zero]
    have h := integral_neg_eq_self (f := A.indicator kernel) (μ := volume)
    simp only [hodd, integral_neg] at h
    linarith
  · intro h
    let B : Set (ℝ × ℝ) := {z | ε ≤ radius z}
    have hB : MeasurableSet B := (isClosed_le continuous_const hrc).measurableSet
    let F := B.indicator (fun z => |kernel z|)
    have hF : Integrable F ((volume : Measure ℝ).prod volume) :=
      (integrable_indicator_iff hB).mpr h.abs
    have hFn (z : ℝ × ℝ) : 0 ≤ F z := by
      by_cases hz : z ∈ B
      · change 0 ≤ B.indicator (fun z => |kernel z|) z
        rw [indicator_of_mem hz]
        exact abs_nonneg _
      · rw [show F z = 0 from indicator_of_notMem hz _]
    let I (x : ℝ) : ℝ := ∫ y : ℝ, F (x,y)
    have hI : Integrable I := hF.integral_prod_left
    have hbound : ∀ᵐ x ∂(volume.restrict (Ioi ε)), (8 * x)⁻¹ ≤ I x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hF.prod_right_ae]
        with x hx hi
      have hx0 := hε.trans hx
      have hl (y : ℝ) (hy : y ∈ Icc 0 x) : 1 / (8 * x ^ 2) ≤ F (x,y) := by
        obtain ⟨hr,hk⟩ := mem_right_sector hx hε hy
        have hmem : (x,y) ∈ B := hr
        change _ ≤ B.indicator _ (x,y)
        rw [indicator_of_mem hmem]
        exact hk
      have hpart : (∫ _y in Icc (0 : ℝ) x, 1 / (8 * x ^ 2)) ≤ ∫ y in Icc 0 x, F (x,y) :=
        setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Icc hl
      have hwhole : (∫ y in Icc 0 x, F (x,y)) ≤ I x :=
        setIntegral_le_integral hi (Eventually.of_forall fun y => hFn (x,y))
      have hv : (∫ _y in Icc (0 : ℝ) x, 1 / (8 * x ^ 2)) = (8 * x)⁻¹ := by
        rw [setIntegral_const, measureReal_def, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal hx0.le, smul_eq_mul]
        field_simp
      exact hv ▸ hpart.trans hwhole
    have hsmall : IntegrableOn (fun x : ℝ => (8 * x)⁻¹) (Ioi ε) := by
      apply hI.integrableOn.mono' (by fun_prop)
      filter_upwards [hbound, ae_restrict_mem measurableSet_Ioi] with x hx hxe
      rw [Real.norm_eq_abs, abs_of_pos (by have := hε.trans hxe; positivity)]
      exact hx
    have hbad : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioi ε) := by
      have hm := hsmall.const_mul (8 : ℝ)
      apply (integrableOn_congr_fun _ measurableSet_Ioi).mp hm
      intro x hx
      have hx0 : 0 < x := hε.trans hx
      change 8 * (8 * x)⁻¹ = x ^ (-1 : ℝ)
      rw [Real.rpow_neg_one]
      field_simp
    have hcontr := (integrableOn_Ioi_rpow_iff hε).mp hbad
    exact (lt_irrefl _ hcontr)

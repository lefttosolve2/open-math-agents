import OMAStatements.S_mo_140407

open MeasureTheory

namespace Task

theorem claim_holds : OMA.S_mo_140407.Claim := by
  intro lam eta hstar L hlam heta
  dsimp
  apply isLUB_csSup
  · refine ⟨0, fun _ => 0, rfl, LipschitzWith.const' 0, ?_⟩
    simp [OMA.S_mo_140407.delta]
  · refine ⟨(Real.exp (-1) / eta) * (∫ h : ℝ, Real.exp (-(lam / 2 * h ^ 2))) /
      (∫ h : ℝ, Real.exp (-(eta * (L : ℝ)) * |h - hstar|) * Real.exp (-(lam / 2 * h ^ 2))), ?_⟩
    rintro r ⟨u, hu0, hlip, rfl⟩
    unfold OMA.S_mo_140407.delta
    set b := eta * (L : ℝ) with hbdef
    set c := b * |hstar| + b ^ 2 / lam with hcdef
    have hb : 0 ≤ b := mul_nonneg heta.le (NNReal.coe_nonneg _)
    have hLnn : 0 ≤ (L : ℝ) := NNReal.coe_nonneg _
    have hucont : Continuous u := hlip.continuous
    have hu_abs : ∀ h : ℝ, |u h| ≤ (L : ℝ) * |h - hstar| := by
      intro h
      have hd := hlip.dist_le_mul h hstar
      simpa [Real.dist_eq, hu0] using hd
    have habs_eta : ∀ h : ℝ, |eta * u h| ≤ b * |h - hstar| := by
      intro h
      calc |eta * u h| = eta * |u h| := by rw [abs_mul, abs_of_pos heta]
        _ ≤ eta * ((L : ℝ) * |h - hstar|) := mul_le_mul_of_nonneg_left (hu_abs h) heta.le
        _ = b * |h - hstar| := by rw [hbdef]; ring
    have hneg : ∀ h : ℝ, -(eta * u h) ≤ b * |h - hstar| :=
      fun h => (neg_le_abs _).trans (habs_eta h)
    have hpos' : ∀ h : ℝ, eta * u h ≤ b * |h - hstar| :=
      fun h => (le_abs_self _).trans (habs_eta h)
    have hquad : ∀ h : ℝ, b * |h| ≤ lam / 4 * h ^ 2 + b ^ 2 / lam := by
      intro h
      have habs2 : |h| ^ 2 = h ^ 2 := sq_abs h
      have hexp : 4 * lam * (lam / 4 * h ^ 2 + b ^ 2 / lam - b * |h|) = (lam * |h| - 2 * b) ^ 2 := by
        field_simp [hlam.ne']
        nlinarith [habs2]
      have hnn : 0 ≤ 4 * lam * (lam / 4 * h ^ 2 + b ^ 2 / lam - b * |h|) := by
        rw [hexp]; exact sq_nonneg _
      have := nonneg_of_mul_nonneg_right hnn (by positivity : (0 : ℝ) < 4 * lam)
      linarith
    have hexp_growth : ∀ h : ℝ, Real.exp (b * |h - hstar|) * Real.exp (-(lam / 2 * h ^ 2)) ≤
        Real.exp c * Real.exp (-(lam / 4 * h ^ 2)) := by
      intro h
      have hd : |h - hstar| ≤ |h| + |hstar| := abs_sub h hstar
      have hmul : b * |h - hstar| ≤ b * (|h| + |hstar|) := mul_le_mul_of_nonneg_left hd hb
      have hq := hquad h
      have hle : b * |h - hstar| ≤ c + lam / 4 * h ^ 2 := by
        have hsplit : b * (|h| + |hstar|) = b * |h| + b * |hstar| := by ring
        rw [hsplit] at hmul
        rw [hcdef]
        linarith
      have hmono := Real.exp_le_exp.mpr hle
      calc Real.exp (b * |h - hstar|) * Real.exp (-(lam / 2 * h ^ 2))
          ≤ Real.exp (c + lam / 4 * h ^ 2) * Real.exp (-(lam / 2 * h ^ 2)) :=
            mul_le_mul_of_nonneg_right hmono (Real.exp_pos _).le
        _ = Real.exp (c + lam / 4 * h ^ 2 + -(lam / 2 * h ^ 2)) := by rw [← Real.exp_add]
        _ = Real.exp (c + -(lam / 4 * h ^ 2)) := by congr 1; ring
        _ = Real.exp c * Real.exp (-(lam / 4 * h ^ 2)) := by rw [Real.exp_add]
    have hg2 : Integrable (fun h : ℝ => Real.exp (-(lam / 2 * h ^ 2))) := by
      simpa only [neg_mul] using integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < lam / 2)
    have hg4 : Integrable (fun h : ℝ => Real.exp (-(lam / 4 * h ^ 2))) := by
      simpa only [neg_mul] using integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < lam / 4)
    have hgD : Integrable (fun h : ℝ => Real.exp c * Real.exp (-(lam / 4 * h ^ 2))) :=
      hg4.const_mul _
    have hD_int : Integrable (fun h : ℝ => Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2))) := by
      apply Integrable.mono' hgD
      · apply Continuous.aestronglyMeasurable; fun_prop
      · refine Filter.Eventually.of_forall (fun h => ?_)
        have hnn : 0 ≤ Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2)) :=
          mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hexp : Real.exp (-(eta * u h)) ≤ Real.exp (b * |h - hstar|) :=
          Real.exp_le_exp.mpr (hneg h)
        calc Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2))
            ≤ Real.exp (b * |h - hstar|) * Real.exp (-(lam / 2 * h ^ 2)) :=
              mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
          _ ≤ Real.exp c * Real.exp (-(lam / 4 * h ^ 2)) := hexp_growth h
    have habs_int : Integrable (fun h : ℝ => |h| * Real.exp (-(lam / 4 * h ^ 2))) := by
      have h0 := (integrable_mul_exp_neg_mul_sq (by positivity : (0 : ℝ) < lam / 4)).abs
      simpa only [abs_mul, Real.abs_exp, neg_mul] using h0
    have hadd : Integrable (fun h : ℝ => (|h| + |hstar|) * Real.exp (-(lam / 4 * h ^ 2))) := by
      have heq : (fun h : ℝ => (|h| + |hstar|) * Real.exp (-(lam / 4 * h ^ 2))) =
          (fun h : ℝ => |h| * Real.exp (-(lam / 4 * h ^ 2)) + |hstar| * Real.exp (-(lam / 4 * h ^ 2))) := by
        ext h; ring
      rw [heq]
      exact habs_int.add (hg4.const_mul _)
    have hgN : Integrable (fun h : ℝ => ((L : ℝ) * Real.exp c) * ((|h| + |hstar|) * Real.exp (-(lam / 4 * h ^ 2)))) :=
      hadd.const_mul _
    have hN_int : Integrable (fun h : ℝ => u h * Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2))) := by
      apply Integrable.mono' hgN
      · apply Continuous.aestronglyMeasurable; fun_prop
      · refine Filter.Eventually.of_forall (fun h => ?_)
        have hexp : Real.exp (-(eta * u h)) ≤ Real.exp (b * |h - hstar|) :=
          Real.exp_le_exp.mpr (hneg h)
        have hule : |u h| ≤ (L : ℝ) * (|h| + |hstar|) := by
          have hd : |h - hstar| ≤ |h| + |hstar| := abs_sub h hstar
          exact (hu_abs h).trans (mul_le_mul_of_nonneg_left hd hLnn)
        have hExpNonneg : 0 ≤ Real.exp (-(eta * u h)) := (Real.exp_pos _).le
        have hnorm : |u h * Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2))| =
            |u h| * Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2)) := by
          rw [abs_mul, abs_mul, Real.abs_exp, Real.abs_exp]
        rw [Real.norm_eq_abs, hnorm]
        have h1 : |u h| * Real.exp (-(eta * u h)) ≤ (L : ℝ) * (|h| + |hstar|) * Real.exp (b * |h - hstar|) := by
          apply mul_le_mul hule hexp hExpNonneg
          exact mul_nonneg hLnn (add_nonneg (abs_nonneg _) (abs_nonneg _))
        calc |u h| * Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2))
            ≤ ((L : ℝ) * (|h| + |hstar|) * Real.exp (b * |h - hstar|)) * Real.exp (-(lam / 2 * h ^ 2)) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = (L : ℝ) * (|h| + |hstar|) * (Real.exp (b * |h - hstar|) * Real.exp (-(lam / 2 * h ^ 2))) := by ring
          _ ≤ (L : ℝ) * (|h| + |hstar|) * (Real.exp c * Real.exp (-(lam / 4 * h ^ 2))) :=
              mul_le_mul_of_nonneg_left (hexp_growth h) (mul_nonneg hLnn (add_nonneg (abs_nonneg _) (abs_nonneg _)))
          _ = ((L : ℝ) * Real.exp c) * ((|h| + |hstar|) * Real.exp (-(lam / 4 * h ^ 2))) := by ring
    have hI_int : Integrable (fun h : ℝ => Real.exp (-b * |h - hstar|) * Real.exp (-(lam / 2 * h ^ 2))) := by
      apply Integrable.mono' hg2
      · apply Continuous.aestronglyMeasurable; fun_prop
      · refine Filter.Eventually.of_forall (fun h => ?_)
        have hnn : 0 ≤ Real.exp (-b * |h - hstar|) * Real.exp (-(lam / 2 * h ^ 2)) :=
          mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact mul_le_of_le_one_left (Real.exp_pos _).le
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (abs_nonneg _)))
    have hI_pos : 0 < ∫ h : ℝ, Real.exp (-b * |h - hstar|) * Real.exp (-(lam / 2 * h ^ 2)) := by
      rw [integral_pos_iff_support_of_nonneg
        (fun h => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hI_int]
      have hsupp : Function.support (fun h : ℝ => Real.exp (-b * |h - hstar|) * Real.exp (-(lam / 2 * h ^ 2))) = Set.univ := by
        ext h
        simp only [Function.support, Set.mem_univ, iff_true]
        exact ne_of_gt (mul_pos (Real.exp_pos _) (Real.exp_pos _))
      rw [hsupp]
      exact isOpen_univ.measure_pos volume Set.univ_nonempty
    have hI_le_D : (∫ h : ℝ, Real.exp (-b * |h - hstar|) * Real.exp (-(lam / 2 * h ^ 2))) ≤
        ∫ h : ℝ, Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2)) := by
      apply integral_mono hI_int hD_int
      intro h
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply Real.exp_le_exp.mpr
      have := hpos' h
      rw [← neg_mul]
      linarith
    have hmax : ∀ h : ℝ, u h * Real.exp (-(eta * u h)) ≤ Real.exp (-1) / eta := by
      intro h
      have hy : eta * u h ≤ Real.exp (eta * u h - 1) := by
        have := Real.add_one_le_exp (eta * u h - 1)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hy (Real.exp_pos (-(eta * u h))).le
      have hexp : Real.exp (eta * u h - 1) * Real.exp (-(eta * u h)) = Real.exp (-1) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp] at hmul
      rw [le_div_iff₀ heta]
      have hcomm : u h * Real.exp (-(eta * u h)) * eta = eta * u h * Real.exp (-(eta * u h)) := by ring
      rw [hcomm]
      exact hmul
    have hN_le : (∫ h : ℝ, u h * Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2))) ≤
        (Real.exp (-1) / eta) * ∫ h : ℝ, Real.exp (-(lam / 2 * h ^ 2)) := by
      have hpt : (fun h : ℝ => u h * Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2))) ≤
          (fun h : ℝ => (Real.exp (-1) / eta) * Real.exp (-(lam / 2 * h ^ 2))) :=
        fun h => mul_le_mul_of_nonneg_right (hmax h) (Real.exp_pos _).le
      have := integral_mono hN_int (hg2.const_mul (Real.exp (-1) / eta)) hpt
      simpa only [integral_const_mul] using this
    have hD_pos : 0 < ∫ h : ℝ, Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2)) :=
      lt_of_lt_of_le hI_pos hI_le_D
    have hA_nn : 0 ≤ (Real.exp (-1) / eta) * ∫ h : ℝ, Real.exp (-(lam / 2 * h ^ 2)) :=
      mul_nonneg (div_nonneg (Real.exp_pos _).le heta.le)
        (integral_nonneg (fun h => (Real.exp_pos _).le))
    calc (∫ h : ℝ, u h * Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2))) /
          (∫ h : ℝ, Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2)))
        ≤ ((Real.exp (-1) / eta) * ∫ h : ℝ, Real.exp (-(lam / 2 * h ^ 2))) /
          (∫ h : ℝ, Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2))) :=
          div_le_div_of_nonneg_right hN_le hD_pos.le
      _ ≤ ((Real.exp (-1) / eta) * ∫ h : ℝ, Real.exp (-(lam / 2 * h ^ 2))) /
          (∫ h : ℝ, Real.exp (-b * |h - hstar|) * Real.exp (-(lam / 2 * h ^ 2))) :=
          div_le_div_of_nonneg_left hA_nn hI_pos hI_le_D

end Task

theorem OMA.solution : type_of% @OMA.S_mo_140407.main := Task.claim_holds

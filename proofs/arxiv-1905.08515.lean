import OMAStatements.S_arxiv_1905_08515

/-!
# Proof of arxiv-1905.08515

Proves Proposition 2 (Section 2.3.1) of del Álamo--Munk:
- By union bound (`measure_iUnion_le`), `P {ω | ∃ i, c * t ≤ |Z i ω|} ≤ ∑ i, P {ω | c * t ≤ |Z i ω|}`.
- Pushing forward along `Z i` uses `P.map (Z i) = gaussianReal 0 (‖u i‖₊ ^ 2)`.
- For `‖u i‖ = 0`, `gaussianReal 0 0 = Measure.dirac 0`. For `σ = ‖u i‖ > 0` and `t > 0`,
  comparing `F(s) = 2 * ∫ y in Ioi s, gaussianPDFReal 0 (σ^2) y` with `G(s) = exp (-s^2 / (2 * σ^2))`
  shows `(G - F)' ≥ 0` on `[0, σ * √(2 / π)]` (hence `F ≤ G` there from `F(0) = 1 = G(0)`), and
  comparing `gaussianPDFReal` with `y * gaussianPDFReal` gives `F(s) ≤ (σ * √(2 / π) / s) * G(s) ≤ G(s)`
  for `s ≥ σ * √(2 / π)`. Since `σ ≤ c`, `exp (-(c * t)^2 / (2 * σ^2)) ≤ exp (-t^2 / 2)`.
-/

namespace OMA.P_arxiv_1905_08515

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

private lemma gaussian_tail_le_exp {σ s : ℝ} (hσ : 0 < σ) (hs : 0 ≤ s) :
    (gaussianReal 0 (σ ^ 2).toNNReal) {y : ℝ | s ≤ |y|} ≤
      ENNReal.ofReal (Real.exp (-(s ^ 2) / (2 * σ ^ 2))) := by
  set v : ℝ≥0 := (σ ^ 2).toNNReal
  have hv_ne : v ≠ 0 := by
    intro h
    have hv0 : (v : ℝ) = 0 := by rw [h]; rfl
    rw [Real.coe_toNNReal _ (sq_nonneg σ)] at hv0
    nlinarith
  have hv_real : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  by_cases hs0 : s = 0
  · subst hs0
    calc
      (gaussianReal 0 v) {y : ℝ | (0 : ℝ) ≤ |y|} ≤ (gaussianReal 0 v) Set.univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ = ENNReal.ofReal (Real.exp (-(0 ^ 2) / (2 * σ ^ 2))) := by simp
  have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have hpdf_nonneg : ∀ y : ℝ, 0 ≤ gaussianPDFReal 0 v y := fun y =>
    gaussianPDFReal_nonneg 0 v y
  have hpdf_even : ∀ y : ℝ, gaussianPDFReal 0 v (-y) = gaussianPDFReal 0 v y := fun y => by
    simp [gaussianPDFReal_def]
  have hmeas_eq : (gaussianReal 0 v) {y : ℝ | s ≤ |y|} =
      ENNReal.ofReal (2 * ∫ y in Ioi s, gaussianPDFReal 0 v y) := by
    have hS : {y : ℝ | s ≤ |y|} = Iic (-s) ∪ Ici s := by
      ext y
      simp [le_abs']
    have hmap : gaussianReal 0 v = volume.withDensity (gaussianPDF 0 v) := by
      unfold gaussianReal
      simp [hv_ne]
    have hint_all : Integrable (gaussianPDFReal 0 v) := integrable_gaussianPDFReal 0 v
    have hint_pos : IntegrableOn (gaussianPDFReal 0 v) (Ioi s) := hint_all.integrableOn
    have hint_neg : IntegrableOn (gaussianPDFReal 0 v) (Iic (-s)) := hint_all.integrableOn
    have hleft_val : (gaussianReal 0 v) (Iic (-s)) = ENNReal.ofReal (∫ y in Ioi s, gaussianPDFReal 0 v y) := by
      rw [hmap, withDensity_apply _ measurableSet_Iic]
      have hsub : ∫⁻ y in Iic (-s), gaussianPDF 0 v y = ∫⁻ y in Iic (-s), ENNReal.ofReal (gaussianPDFReal 0 v y) :=
        setLIntegral_congr_fun measurableSet_Iic fun y _ => by
          simp [gaussianPDF_def]
      rw [hsub, ← ofReal_integral_eq_lintegral_ofReal hint_neg (ae_of_all _ fun y => hpdf_nonneg y)]
      congr 1
      rw [← integral_comp_neg_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => hpdf_even y
    have hright_val : (gaussianReal 0 v) (Ici s) = ENNReal.ofReal (∫ y in Ioi s, gaussianPDFReal 0 v y) := by
      rw [hmap, withDensity_apply _ measurableSet_Ici]
      have hsub : ∫⁻ y in Ici s, gaussianPDF 0 v y = ∫⁻ y in Ioi s, ENNReal.ofReal (gaussianPDFReal 0 v y) := by
        rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
        exact setLIntegral_congr_fun measurableSet_Ioi fun y _ => by
          simp [gaussianPDF_def]
      rw [hsub, ← ofReal_integral_eq_lintegral_ofReal hint_pos (ae_of_all _ fun y => hpdf_nonneg y)]
    have hdisj : Disjoint (Iic (-s)) (Ici s) := by
      rw [Set.disjoint_iff]
      intro y ⟨h1, h2⟩
      rw [mem_Iic] at h1
      rw [mem_Ici] at h2
      linarith
    rw [hS, measure_union hdisj measurableSet_Ici, hleft_val, hright_val, ← ENNReal.ofReal_add
      (setIntegral_nonneg measurableSet_Ioi fun y _ => hpdf_nonneg y)
      (setIntegral_nonneg measurableSet_Ioi fun y _ => hpdf_nonneg y), two_mul]
  rw [hmeas_eq]
  apply ENNReal.ofReal_le_ofReal
  have hint_all : Integrable (gaussianPDFReal 0 v) := integrable_gaussianPDFReal 0 v
  let F : ℝ → ℝ := fun u => 2 * ∫ y in Ioi u, gaussianPDFReal 0 v y
  let G : ℝ → ℝ := fun u => Real.exp (-(u ^ 2) / (2 * σ ^ 2))
  have hpdf_formula : ∀ y : ℝ, gaussianPDFReal 0 v y =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(y ^ 2) / (2 * σ ^ 2)) := by
    intro y
    rw [gaussianPDFReal_def, hv_real]
    simp [sub_zero]
  have hF0 : F 0 = 1 := by
    dsimp [F]
    have hsum : (∫ y in Iic (0 : ℝ), gaussianPDFReal 0 v y) +
        (∫ y in Ioi (0 : ℝ), gaussianPDFReal 0 v y) = ∫ y : ℝ, gaussianPDFReal 0 v y := by
      rw [← setIntegral_union (Set.disjoint_iff.mpr fun y ⟨h1, h2⟩ => by
            rw [mem_Iic] at h1; rw [mem_Ioi] at h2; linarith)
        measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn, Iic_union_Ioi, setIntegral_univ]
    have hleft_eq : ∫ y in Iic (0 : ℝ), gaussianPDFReal 0 v y = ∫ y in Ioi (0 : ℝ), gaussianPDFReal 0 v y := by
      have h0 : Iic (0 : ℝ) = Iic (-(0 : ℝ)) := by simp
      rw [h0, ← integral_comp_neg_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => hpdf_even y
    have htot : ∫ y : ℝ, gaussianPDFReal 0 v y = 1 := integral_gaussianPDFReal_eq_one 0 hv_ne
    linarith
  have hG0 : G 0 = 1 := by simp [G]
  have hF_hasDeriv : ∀ u : ℝ, HasDerivAt F (-2 * gaussianPDFReal 0 v u) u := by
    intro u
    have hcont : Continuous (gaussianPDFReal 0 v) := by
      have : gaussianPDFReal 0 v = fun y => (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(y ^ 2) / (2 * σ ^ 2)) :=
        funext hpdf_formula
      rw [this]
      fun_prop
    have h1 : ∀ a : ℝ, HasDerivAt (fun t : ℝ => ∫ y in Ioi t, gaussianPDFReal 0 v y)
        (-gaussianPDFReal 0 v a) a := by
      intro a
      let P : ℝ → ℝ := fun t => ∫ y in (0 : ℝ)..t, gaussianPDFReal 0 v y
      have hP : ∀ t, HasDerivAt P (gaussianPDFReal 0 v t) t := fun t =>
        intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
          hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
      have heq : (fun t : ℝ => ∫ y in Ioi t, gaussianPDFReal 0 v y) =
          fun t => (∫ y in Ioi (0 : ℝ), gaussianPDFReal 0 v y) - P t := by
        ext t
        rcases le_total 0 t with ht | ht
        · have hdisj1 : Disjoint (Ioc 0 t) (Ioi t) :=
            Set.disjoint_iff.mpr fun y ⟨h1, h2⟩ => by
              rw [mem_Ioc] at h1; rw [mem_Ioi] at h2; linarith
          have hs1 := setIntegral_union hdisj1 measurableSet_Ioi
            ((hcont.integrableOn_Icc (a := 0) (b := t)).mono_set Ioc_subset_Icc_self)
            hint_all.integrableOn
          have huni : Ioc 0 t ∪ Ioi t = Ioi (0 : ℝ) := by
            ext y; simp only [mem_union, mem_Ioc, mem_Ioi]; constructor
            · rintro (⟨h1, _⟩ | h2); exact h1; linarith
            · intro hy; rcases le_or_gt y t with hle | hgt; exact Or.inl ⟨hy, hle⟩; exact Or.inr hgt
          rw [huni] at hs1
          dsimp only [P]
          rw [intervalIntegral.integral_of_le ht]
          linarith
        · have hdisj2 : Disjoint (Ioc t 0) (Ioi 0) :=
            Set.disjoint_iff.mpr fun y ⟨h1, h2⟩ => by
              rw [mem_Ioc] at h1; rw [mem_Ioi] at h2; linarith
          have hs1 := setIntegral_union hdisj2 measurableSet_Ioi
            ((hcont.integrableOn_Icc (a := t) (b := 0)).mono_set Ioc_subset_Icc_self)
            hint_all.integrableOn
          have huni : Ioc t 0 ∪ Ioi 0 = Ioi t := by
            ext y; simp only [mem_union, mem_Ioc, mem_Ioi]; constructor
            · rintro (⟨h1, _⟩ | h2); exact h1; linarith
            · intro hy; rcases le_or_gt y 0 with hle | hgt; exact Or.inl ⟨hy, hle⟩; exact Or.inr hgt
          rw [huni] at hs1
          dsimp only [P]
          rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]
          linarith
      rw [heq]
      exact (hasDerivAt_const a _).sub (hP a) |>.congr_deriv (by ring)
    exact ((h1 u).const_mul 2).congr_deriv (by ring)
  have hG_hasDeriv : ∀ u : ℝ, HasDerivAt G (-(u / σ ^ 2) * G u) u := by
    intro u
    have harg : HasDerivAt (fun x : ℝ => -(x ^ 2) / (2 * σ ^ 2)) (-(u / σ ^ 2)) u := by
      have hp := ((hasDerivAt_pow 2 u).neg).div_const (2 * σ ^ 2)
      refine hp.congr_deriv ?_
      have hne : σ ≠ 0 := hσ.ne'
      field_simp
      ring
    exact (harg.exp).congr_deriv (by dsimp [G]; ring)
  set c₀ : ℝ := σ * Real.sqrt (2 / Real.pi)
  have hsqrt_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hc₀_pos : 0 < c₀ := mul_pos hσ hsqrt_pos
  have hcoeff : 2 * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ = Real.sqrt (2 / Real.pi) / σ := by
    have h1 : Real.sqrt (2 * Real.pi * σ ^ 2) = σ * Real.sqrt (2 * Real.pi) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_comm]
    rw [h1]
    have h2 : Real.sqrt (2 / Real.pi) = 2 / Real.sqrt (2 * Real.pi) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2), ← Real.sqrt_div (by positivity)]
      congr 1
      field_simp
      ring
    rw [h2]
    field_simp [hσ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
  rcases le_or_gt s c₀ with hsc | hcs
  · let D : ℝ → ℝ := fun u => G u - F u
    have hD_deriv : ∀ u ∈ uIcc (0 : ℝ) s,
        HasDerivAt D ((Real.sqrt (2 / Real.pi) / σ - u / σ ^ 2) * G u) u := by
      intro u _
      have hd := (hG_hasDeriv u).sub (hF_hasDeriv u)
      refine hd.congr_deriv ?_
      rw [hpdf_formula u]
      dsimp [G]
      linear_combination (Real.exp (-(u ^ 2) / (2 * σ ^ 2))) * hcoeff
    have hD_nonneg : ∀ u ∈ Ioo (0 : ℝ) s, 0 ≤ (Real.sqrt (2 / Real.pi) / σ - u / σ ^ 2) * G u := by
      intro u hu
      have huc : u ≤ c₀ := hu.2.le.trans hsc
      have hlin : u / σ ^ 2 ≤ Real.sqrt (2 / Real.pi) / σ := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hσ) hσ]
        dsimp [c₀] at huc
        nlinarith
      exact mul_nonneg (sub_nonneg.mpr hlin) (Real.exp_pos _).le
    have hD_cont : ContinuousOn D (Icc 0 s) := by
      intro u _
      exact ((hG_hasDeriv u).sub (hF_hasDeriv u)).continuousAt.continuousWithinAt
    have hD0_le : D 0 ≤ D s := by
      by_contra! hlt
      obtain ⟨u, hu_mem, hu_eq⟩ := exists_hasDerivAt_eq_slope D _ hs_pos hD_cont
        (fun u hu => hD_deriv u (Ioo_subset_Icc_self hu |> fun h => by rwa [uIcc_of_le hs_pos.le]))
      have hneg : (D s - D 0) / (s - 0) < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hs_pos)
      have hpos := hD_nonneg u hu_mem
      linarith
    have hD0 : D 0 = 0 := by dsimp [D]; rw [hG0, hF0, sub_self]
    have hDs : 0 ≤ D s := hD0 ▸ hD0_le
    dsimp [D] at hDs
    linarith
  · have hint_y : IntegrableOn (fun y : ℝ => y * Real.exp (-(y ^ 2) / (2 * σ ^ 2))) (Ioi s) := by
      have hgauss_int : IntegrableOn (fun y : ℝ => (2 * σ) * Real.exp (-(y ^ 2) / (4 * σ ^ 2))) (Ioi s) := by
        have hg := integrable_gaussianPDFReal 0 ((2 * σ ^ 2).toNNReal)
        have hsc : Integrable (fun y : ℝ => (2 * σ * Real.sqrt (2 * Real.pi * (2 * σ ^ 2))) *
            gaussianPDFReal 0 ((2 * σ ^ 2).toNNReal) y) := hg.const_mul _
        refine (hsc.congr (ae_of_all _ fun y => ?_)).integrableOn
        rw [gaussianPDFReal_def, Real.coe_toNNReal _ (by positivity)]
        simp only [sub_zero]
        have hpos : 0 < Real.sqrt (2 * Real.pi * (2 * σ ^ 2)) := Real.sqrt_pos.mpr (by positivity)
        field_simp [hpos.ne']
        congr 1
        ring
      refine hgauss_int.mono' (ContinuousOn.aestronglyMeasurable (by fun_prop) measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy_pos : 0 < y := hs_pos.trans hy
      rw [Real.norm_of_nonneg (mul_nonneg hy_pos.le (Real.exp_pos _).le)]
      have hexp_ge : 1 + y ^ 2 / (4 * σ ^ 2) ≤ Real.exp (y ^ 2 / (4 * σ ^ 2)) :=
        add_comm (y ^ 2 / (4 * σ ^ 2)) 1 ▸ Real.add_one_le_exp (y ^ 2 / (4 * σ ^ 2))
      have hyle : y ≤ 2 * σ * Real.exp (y ^ 2 / (4 * σ ^ 2)) := by
        have hq : 0 ≤ (y - σ) ^ 2 + 3 * σ ^ 2 := by positivity
        have hpoly : 2 * σ * y ≤ 4 * σ ^ 2 + y ^ 2 := by nlinarith
        have haux : 2 * σ * (1 + y ^ 2 / (4 * σ ^ 2)) = (4 * σ ^ 2 + y ^ 2) / (2 * σ) := by
          field_simp [hσ.ne']
          ring
        have h1 : y ≤ 2 * σ * (1 + y ^ 2 / (4 * σ ^ 2)) := by
          rw [haux, le_div_iff₀ (by positivity : 0 < 2 * σ)]
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
      calc
        y * Real.exp (-(y ^ 2) / (2 * σ ^ 2))
          ≤ (2 * σ * Real.exp (y ^ 2 / (4 * σ ^ 2))) * Real.exp (-(y ^ 2) / (2 * σ ^ 2)) :=
            mul_le_mul_of_nonneg_right hyle (Real.exp_pos _).le
        _ = 2 * σ * Real.exp (-(y ^ 2) / (4 * σ ^ 2)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
    have hint_mul : ∫ y in Ioi s, y * Real.exp (-(y ^ 2) / (2 * σ ^ 2)) =
        σ ^ 2 * Real.exp (-(s ^ 2) / (2 * σ ^ 2)) := by
      let H : ℝ → ℝ := fun y => -(σ ^ 2) * Real.exp (-(y ^ 2) / (2 * σ ^ 2))
      have hH_deriv : ∀ y ∈ Ici s, HasDerivAt H (y * Real.exp (-(y ^ 2) / (2 * σ ^ 2))) y := by
        intro y _
        have harg : HasDerivAt (fun x : ℝ => -(x ^ 2) / (2 * σ ^ 2)) (-(y / σ ^ 2)) y := by
          have hp := ((hasDerivAt_pow 2 y).neg).div_const (2 * σ ^ 2)
          refine hp.congr_deriv ?_
          field_simp [hσ.ne']
          ring
        refine ((harg.exp).const_mul (-(σ ^ 2))).congr_deriv ?_
        field_simp [hσ.ne']
      have hH_lim : Tendsto H atTop (𝓝 0) := by
        have h1 : Tendsto (fun y : ℝ => -(y ^ 2) / (2 * σ ^ 2)) atTop atBot := by
          have hp : Tendsto (fun y : ℝ => y ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
          have hn : Tendsto (fun y : ℝ => -(y ^ 2)) atTop atBot := tendsto_neg_atTop_atBot.comp hp
          exact Tendsto.atBot_div_const (by positivity : 0 < 2 * σ ^ 2) hn
        have h2 : Tendsto (fun y : ℝ => Real.exp (-(y ^ 2) / (2 * σ ^ 2))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp h1
        have h3 := (tendsto_const_nhds (x := -(σ ^ 2))).mul h2
        rw [mul_zero] at h3
        exact h3
      have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hH_deriv hint_y hH_lim
      dsimp [H] at hres
      linarith
    have hint_le : ∫ y in Ioi s, gaussianPDFReal 0 v y ≤
        (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * (σ ^ 2 / s * Real.exp (-(s ^ 2) / (2 * σ ^ 2))) := by
      have hbound : ∫ y in Ioi s, gaussianPDFReal 0 v y ≤
          ∫ y in Ioi s, ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ / s) * (y * Real.exp (-(y ^ 2) / (2 * σ ^ 2))) := by
        refine setIntegral_mono_on hint_all.integrableOn (hint_y.const_mul _) measurableSet_Ioi fun y hy => ?_
        · rw [hpdf_formula y]
          have hy_le : 1 ≤ y / s := (one_le_div hs_pos).mpr hy.le
          have hmul := mul_le_mul_of_nonneg_right hy_le (Real.exp_pos (-(y ^ 2) / (2 * σ ^ 2))).le
          rw [one_mul] at hmul
          have hpos : 0 ≤ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by positivity
          calc
            (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(y ^ 2) / (2 * σ ^ 2))
              ≤ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * ((y / s) * Real.exp (-(y ^ 2) / (2 * σ ^ 2))) :=
                mul_le_mul_of_nonneg_left hmul hpos
            _ = ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ / s) * (y * Real.exp (-(y ^ 2) / (2 * σ ^ 2))) := by
                ring
      rw [integral_const_mul, hint_mul] at hbound
      refine hbound.trans_eq ?_
      ring
    calc
      2 * ∫ y in Ioi s, gaussianPDFReal 0 v y
        ≤ 2 * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * (σ ^ 2 / s * Real.exp (-(s ^ 2) / (2 * σ ^ 2)))) :=
          by linarith
      _ = (c₀ / s) * Real.exp (-(s ^ 2) / (2 * σ ^ 2)) := by
          dsimp [c₀]
          rw [show (2 : ℝ) * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * (σ ^ 2 / s * Real.exp (-(s ^ 2) / (2 * σ ^ 2)))) =
              (2 * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) * (σ ^ 2 / s * Real.exp (-(s ^ 2) / (2 * σ ^ 2))) by ring, hcoeff]
          field_simp [hσ.ne', hs_pos.ne']
      _ ≤ 1 * Real.exp (-(s ^ 2) / (2 * σ ^ 2)) := by
          exact mul_le_mul_of_nonneg_right ((div_le_one hs_pos).mpr hcs.le) (Real.exp_pos _).le
      _ = G s := one_mul _

end OMA.P_arxiv_1905_08515

open OMA.S_arxiv_1905_08515 OMA.P_arxiv_1905_08515 MeasureTheory ProbabilityTheory Set in
open scoped ENNReal NNReal in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_08515.main := by
  intro Ω X ι _ _ _ P _ ν u Z c t hc ht hu hmeas hgauss
  have hU : {ω | ∃ i, c * t ≤ |Z i ω|} = ⋃ i : ι, {ω | c * t ≤ |Z i ω|} := by
    ext ω; simp
  rw [hU]
  refine (measure_iUnion_le _).trans ?_
  calc
    ∑' i : ι, P {ω | c * t ≤ |Z i ω|}
      = ∑ i : ι, P {ω | c * t ≤ |Z i ω|} := tsum_fintype _
    _ ≤ ∑ i : ι, ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hS_meas : MeasurableSet {y : ℝ | c * t ≤ |y|} :=
          measurableSet_le measurable_const continuous_abs.measurable
        have hpush : P {ω | c * t ≤ |Z i ω|} = (P.map (Z i)) {y : ℝ | c * t ≤ |y|} := by
          rw [Measure.map_apply (hmeas i) hS_meas]
          rfl
        rw [hpush, hgauss i]
        by_cases hσ0 : ‖u i‖ = 0
        · have hv0 : ‖u i‖₊ ^ 2 = 0 := by
            ext; simp [hσ0]
          rw [hv0, gaussianReal_zero_var]
          by_cases ht0 : t = 0
          · subst ht0
            have hexp0 : ENNReal.ofReal (Real.exp (-((0 : ℝ) ^ 2) / 2)) = 1 := by norm_num
            rw [hexp0, mul_zero]
            exact prob_le_one (μ := Measure.dirac 0)
          · have hct : 0 < c * t := mul_pos hc (lt_of_le_of_ne ht (Ne.symm ht0))
            rw [Measure.dirac_apply' _ hS_meas, Set.indicator_of_notMem]
            · exact bot_le
            · simp [hct]
        · have hσ_pos : 0 < ‖u i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hσ0)
          have hv_eq : ‖u i‖₊ ^ 2 = (‖u i‖ ^ 2).toNNReal := by
            ext; simp [Real.coe_toNNReal _ (sq_nonneg _)]
          rw [hv_eq]
          refine (gaussian_tail_le_exp hσ_pos (mul_nonneg hc.le ht)).trans ?_
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have hσc : ‖u i‖ ≤ c := hu i
          have hsq_le : t ^ 2 * ‖u i‖ ^ 2 ≤ (c * t) ^ 2 := by
            nlinarith [sq_nonneg t, mul_nonneg (sub_nonneg.mpr hσc) (add_nonneg hσ_pos.le hc.le)]
          rw [neg_div, neg_div, neg_le_neg_iff]
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2) (by positivity)]
          linarith
    _ = (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

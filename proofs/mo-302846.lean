import OMAStatements.S_mo_302846
import Mathlib

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_302846.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    unfold OMA.S_mo_302846.functional
    congr 2
    exact integral_congr_ae (h.mono fun x hx => by show |u x| = |v x|; rw [hx])
  · intro u z
    unfold OMA.S_mo_302846.functional
    congr 2
    exact integral_sub_right_eq_self (fun x => |u x|) z
  · rintro ⟨f, hf, H⟩
    have h00 : f (0, 0) = 0 := by
      have h0 := H (fun _ => 0) contDiff_const HasCompactSupport.zero
      simpa [OMA.S_mo_302846.functional] using h0
    let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    have hz : ∀ x : ℝ, x ∉ tsupport φ → φ x = 0 ∧ deriv φ x = 0 := fun x hx =>
      ⟨image_eq_zero_of_notMem_tsupport hx,
        Function.notMem_support.mp fun h => hx (support_deriv_subset h)⟩
    have hts : ∀ x : ℝ, 2 < |x| → x ∉ tsupport φ := by
      intro x hx
      rw [φ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact not_le.mpr hx
    have hgm : Measurable (fun x : ℝ => f (φ x, deriv φ x)) :=
      hf.comp (φ.continuous.measurable.prodMk (measurable_deriv φ))
    have hd : Differentiable ℝ φ := (φ.contDiff (n := 1)).differentiable (by simp)
    have hderiv : ∀ x : ℝ, deriv (fun y : ℝ => φ y + φ (y - 6)) x = deriv φ x + deriv φ (x - 6) := by
      intro x
      have h1 : DifferentiableAt ℝ (fun y : ℝ => φ y) x := hd x
      have h2' : DifferentiableAt ℝ (fun y : ℝ => y - 6) x := differentiableAt_id.sub_const 6
      have h2 : DifferentiableAt ℝ (fun y : ℝ => φ (y - 6)) x :=
        DifferentiableAt.comp (g := ⇑φ) (f := fun y : ℝ => y - 6) x (hd (x - 6)) h2'
      have h3 := deriv_add h1 h2
      rw [deriv_comp_sub_const] at h3
      exact h3
    have hpt : ∀ x : ℝ, f (φ x + φ (x - 6), deriv (fun y : ℝ => φ y + φ (y - 6)) x) =
        f (φ x, deriv φ x) + f (φ (x - 6), deriv φ (x - 6)) := by
      intro x
      rw [hderiv x]
      rcases le_or_gt x 3 with hx | hx
      · have hx' : x - 6 ∉ tsupport φ := hts _ (by rw [abs_of_neg (by linarith)]; linarith)
        obtain ⟨e1, e2⟩ := hz _ hx'
        rw [e1, e2, add_zero, add_zero, h00, add_zero]
      · have hx' : x ∉ tsupport φ := hts _ (by rw [abs_of_pos (by linarith)]; linarith)
        obtain ⟨e1, e2⟩ := hz _ hx'
        rw [e1, e2, zero_add, zero_add, h00, zero_add]
    have hI : 0 < ∫ x, φ x := φ.integral_pos
    have hint : Integrable (fun x : ℝ => φ x) := φ.integrable
    have habs1 : (∫ x, |φ x|) = ∫ x, φ x := by
      congr 1
      funext x
      exact abs_of_nonneg φ.nonneg
    have habs2 : (∫ x, |φ x + φ (x - 6)|) = 2 * ∫ x, φ x := by
      have e : (fun x : ℝ => |φ x + φ (x - 6)|) = fun x => φ x + φ (x - 6) := by
        funext x
        exact abs_of_nonneg (add_nonneg φ.nonneg φ.nonneg)
      rw [e, integral_add hint (hint.comp_sub_right 6),
        integral_sub_right_eq_self (μ := volume) φ 6]
      ring
    have hc2 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => φ (x - 6)) :=
      φ.contDiff.comp (contDiff_id.sub contDiff_const)
    have hs2 : HasCompactSupport (fun x : ℝ => φ (x - 6)) :=
      φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight 6)
    have H1 := H (fun x => φ x) φ.contDiff φ.hasCompactSupport
    have H2 := H (fun x => φ x + φ (x - 6)) (φ.contDiff.add hc2) (φ.hasCompactSupport.add hs2)
    unfold OMA.S_mo_302846.functional at H1 H2
    rw [habs1] at H1
    rw [habs2] at H2
    have e2 : (∫⁻ x, f (φ x + φ (x - 6), deriv (fun y : ℝ => φ y + φ (y - 6)) x)) =
        2 * ∫⁻ x, f (φ x, deriv φ x) := by
      rw [lintegral_congr hpt, lintegral_add_left hgm,
        lintegral_sub_right_eq_self (fun x : ℝ => f (φ x, deriv φ x)) 6, two_mul]
    rw [e2, ← H1] at H2
    have h3 : (2 : ℝ≥0∞) * ENNReal.ofReal ((∫ x, φ x) ^ 2) =
        ENNReal.ofReal (2 * (∫ x, φ x) ^ 2) := by
      rw [ENNReal.ofReal_mul (by norm_num)]
      simp
    rw [h3, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at H2
    nlinarith [hI, mul_pos hI hI]

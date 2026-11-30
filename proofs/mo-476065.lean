import OMAStatements.S_mo_476065
import Mathlib

namespace OMA.P_mo_476065
open Filter MeasureTheory Set Complex
open scoped ENNReal Topology

noncomputable def fz (z : ℂ) : ℂ := Complex.exp (-1 / z ^ 2) - 1

theorem fz_real (x : ℝ) : fz x = ((Real.exp (-1 / x ^ 2) - 1 : ℝ) : ℂ) := by
  simp [fz, Complex.ofReal_exp]

theorem cont_at (z : ℂ) (hz : z ≠ 0) : ContinuousAt fz z := by
  have h2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  exact ((continuousAt_const.div (continuousAt_id.pow 2) h2).cexp).sub continuousAt_const

theorem diff_at (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℂ fz z := by
  have h2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  unfold fz
  exact ((differentiableAt_const (-1 : ℂ)).div (differentiableAt_pow 2) h2).cexp.sub_const 1

theorem bound (x : ℝ) : ‖fz x‖ ≤ 2 * (1 + x ^ 2)⁻¹ := by
  rw [fz_real, Complex.norm_real, Real.norm_eq_abs]
  by_cases hx : x = 0
  · subst hx; simp; try positivity
  · have hx2 : 0 < x ^ 2 := by positivity
    set u := 1 / x ^ 2 with hu
    have hu0 : 0 < u := by positivity
    have hux : u * x ^ 2 = 1 := by rw [hu]; field_simp
    have e : -1 / x ^ 2 = -u := by rw [hu]; ring
    rw [e]
    have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he2 : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
    rw [abs_of_nonpos (by linarith)]
    have hpos : 0 < 1 + x ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hexp := Real.exp_pos (-u)
    nlinarith

end OMA.P_mo_476065

open Filter MeasureTheory Set Complex OMA.P_mo_476065 in
open scoped ENNReal Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476065.main) := by
  intro h
  have hopen : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne_fun continuous_im continuous_const
  have hne : ∀ z : ℂ, z.im ≠ 0 → z ≠ 0 := fun z hz h0 => hz (by rw [h0]; simp)
  have hana : AnalyticOnNhd ℂ fz {z : ℂ | z.im ≠ 0} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (diff_at z (hne z hz)).differentiableWithinAt)
      hopen
  have hmeas : Measurable (fun x : ℝ => fz x) := by unfold fz; fun_prop
  have hmem : MemLp (fun x : ℝ => fz x) (2 : ℝ≥0∞) volume := by
    have hg : MemLp (fun x : ℝ => 2 * (1 + x ^ 2)⁻¹) (2 : ℝ≥0∞) volume := by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      refine Integrable.mono' (integrable_inv_one_add_sq.const_mul 4) (by fun_prop) ?_
      refine Eventually.of_forall (fun x => ?_)
      have hpos : 0 < 1 + x ^ 2 := by positivity
      have hle : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have hge : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith
    refine hg.of_le hmeas.aestronglyMeasurable (Eventually.of_forall (fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact bound x
  have hae : ∀ᵐ x : ℝ, x ≠ 0 := by
    rw [ae_iff]; simp
  have hlim : ∀ (s : ℂ), ∀ x : ℝ, x ≠ 0 →
      Tendsto (fun ε : ℝ => fz ((x : ℂ) + (ε : ℂ) * s)) (𝓝[>] (0 : ℝ)) (𝓝 (fz x)) := by
    intro s x hx
    have hc := cont_at (x : ℂ) (by exact_mod_cast hx)
    have ht : Tendsto (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * s) (𝓝 (0 : ℝ)) (𝓝 (x : ℂ)) := by
      have : Continuous (fun ε : ℝ => (x : ℂ) + (ε : ℂ) * s) := by fun_prop
      simpa using this.tendsto 0
    exact hc.tendsto.comp (ht.mono_left nhdsWithin_le_nhds)
  obtain ⟨F, hF, hEq⟩ := h fz hana ⟨2, by norm_num, by norm_num, fun x => fz x, fun x => fz x,
    by filter_upwards [hae] with x hx; exact hlim I x hx,
    by filter_upwards [hae] with x hx
       have := hlim (-I) x hx
       simpa [sub_eq_add_neg, mul_neg] using this,
    hmem, hmem, Eventually.of_forall (fun _ => rfl)⟩
  -- F is continuous at 0 but blows up along the imaginary axis
  have hcont : ContinuousAt F 0 := (hF 0 (Set.mem_univ _)).continuousAt
  have ht : Tendsto (fun y : ℝ => F ((y : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) := by
    have : Tendsto (fun y : ℝ => (y : ℂ) * I) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      have : Continuous (fun y : ℝ => (y : ℂ) * I) := by fun_prop
      simpa using this.tendsto 0
    exact hcont.tendsto.comp (this.mono_left nhdsWithin_le_nhds)
  have hval : ∀ y : ℝ, 0 < y → ‖F ((y : ℂ) * I)‖ = Real.exp (1 / y ^ 2) - 1 := by
    intro y hy
    have him : ((y : ℂ) * I).im ≠ 0 := by simp; exact hy.ne'
    rw [← hEq him]
    have hsq : ((y : ℂ) * I) ^ 2 = -((y ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [mul_pow, I_sq]; ring
    have : fz ((y : ℂ) * I) = ((Real.exp (1 / y ^ 2) - 1 : ℝ) : ℂ) := by
      unfold fz
      rw [hsq, show (-1 : ℂ) / -((y ^ 2 : ℝ) : ℂ) = ((1 / y ^ 2 : ℝ) : ℂ) by push_cast; ring]
      push_cast [Complex.ofReal_exp]
      rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    have := Real.add_one_le_exp (1 / y ^ 2)
    rw [abs_of_nonneg (by have : 0 ≤ 1 / y ^ 2 := by positivity
                          linarith)]
  set B := ‖F 0‖ + 1 with hBdef
  have hB0 : 0 < B := by rw [hBdef]; positivity
  have hev1 : ∀ᶠ y : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖F ((y : ℂ) * Complex.I)‖ < B := by
    have := (continuous_norm.tendsto (F 0)).comp ht
    exact this.eventually (gt_mem_nhds (show ‖F 0‖ < B by rw [hBdef]; linarith))
  have hev2 : ∀ᶠ y : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < y ∧ y < 1 / (B + 1) := by
    have hB : 0 < 1 / (B + 1) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hB] with y hy
    exact hy
  obtain ⟨y, h1, h2, h3⟩ := (hev1.and hev2).exists
  rw [hval y h2] at h1
  have hlt1 : 1 / (B + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hy1 : y < 1 := lt_trans h3 hlt1
  have hy2 : y ^ 2 < 1 / (B + 1) := lt_of_le_of_lt (by nlinarith) h3
  rw [lt_div_iff₀ (by linarith)] at hy2
  have hinv : B + 1 < 1 / y ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hexp := Real.add_one_le_exp (1 / y ^ 2)
  linarith

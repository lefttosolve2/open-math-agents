import OMAStatements.S_mo_462200
import Mathlib

open OMA.S_mo_462200 MeasureTheory
open scoped Topology

private noncomputable def gauss (x : ℝ) : ℝ := Real.exp (-Real.pi * x^2)

private theorem gauss_smooth : ContDiff ℝ ⊤ gauss := by
  unfold gauss
  fun_prop

private theorem gauss_decay : decay gauss := by
  refine ⟨Real.exp Real.pi, Real.pi, Real.exp_pos _, Real.pi_pos, ?_⟩
  intro x
  rw [gauss, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq := sq_nonneg (|x| - 1/2)
  have hh : |x| ^ 2 = x^2 := sq_abs x
  nlinarith [Real.pi_pos, mul_nonneg (le_of_lt Real.pi_pos) (show 0 ≤ x^2 - |x| + 1 by nlinarith)]

private noncomputable def linpoly : Polynomial ℝ := Polynomial.C 2 * Polynomial.X

private theorem dsq_lin : dsq linpoly 0 1 = 1 := by
  have hd : linpoly.derivative = Polynomial.C 2 := by simp [linpoly]
  unfold dsq
  rw [hd]
  apply le_antisymm
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro z ⟨x, rfl⟩
      simp only [Polynomial.eval_C]
      positivity
    · refine ⟨0, ?_⟩
      norm_num
  · apply le_csInf
    · exact ⟨_, ⟨0, rfl⟩⟩
    · rintro z ⟨x, rfl⟩
      simp only [Polynomial.eval_C]
      nlinarith [sq_nonneg x]

private theorem overlap_lin (h : ℝ) (hh : 0 < h) :
    overlap gauss linpoly 0 1 h = (coeff h * Real.sqrt (h/(1+h)) : ℝ) := by
  unfold overlap
  have heval : ∀ y : ℝ, linpoly.eval y = 2*y := by intro y; simp [linpoly]
  have hi (y : ℝ) : star (packet 0 1 h y) * state gauss linpoly h y =
      (coeff h * Real.exp (-(Real.pi * (1 + 1/h)) * y^2) : ℝ) := by
    simp [packet, state, heval, gauss, ← Complex.exp_conj]
    simp only [map_ofNat]
    ring_nf
    simp only [mul_assoc]
    repeat rw [← Complex.exp_add]
    congr 1 <;> ring
  simp_rw [hi]
  rw [integral_complex_ofReal, integral_const_mul, integral_gaussian]
  congr 2
  have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  congr 1
  field_simp
  ring


private theorem coeff_ge_one (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) : 1 ≤ coeff h := by
  unfold coeff
  have h1 : (1 : ℝ) ≤ 2/h := by rw [le_div_iff₀ hh]; linarith
  have h2 : (1 : ℝ) ≤ Real.sqrt (2/h) := by
    simpa using Real.sqrt_le_sqrt h1
  simpa using Real.sqrt_le_sqrt h2

private theorem overlap_lower (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) :
    h / 2 ≤ ‖overlap gauss linpoly 0 1 h‖ := by
  rw [overlap_lin h hh]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  have hc : 1 ≤ coeff h := coeff_ge_one h hh hh1
  have hs : 0 ≤ Real.sqrt (h / (1+h)) := Real.sqrt_nonneg _
  rw [abs_of_nonneg (mul_nonneg (by linarith) hs)]
  have hv : h / 2 ≤ Real.sqrt (h/(1+h)) := by
    have hs2 := Real.sq_sqrt (show 0 ≤ h/(1+h) by positivity)
    have hrat : h / 2 ≤ h/(1+h) := by
      apply (le_div_iff₀ (by linarith : 0 < 1+h)).2
      nlinarith
    nlinarith [sq_nonneg (Real.sqrt (h/(1+h)) - h/2)]
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462200.main) := by
  intro H
  obtain ⟨F, C₁, C₂, hF, hC₁, hC₂, bound⟩ := H gauss linpoly gauss_smooth gauss_decay
  have ht : Filter.Tendsto (fun t : ℝ => F 0 * (t ^ (C₁ + 1) * Real.exp (-C₂ * t))) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (C₁+1) C₂ hC₂).const_mul (F 0)
  have hev : ∀ᶠ t : ℝ in Filter.atTop, F 0 * (t ^ (C₁ + 1) * Real.exp (-C₂ * t)) < 1/2 :=
    (tendsto_order.1 ht).2 _ (by norm_num)
  obtain ⟨t, ht1, htlt⟩ : ∃ t : ℝ, 1 ≤ t ∧ F 0 * (t ^ (C₁ + 1) * Real.exp (-C₂ * t)) < 1/2 := by
    obtain ⟨t, ht⟩ := Filter.eventually_atTop.1 hev
    exact ⟨max t 1, le_max_right _ _, ht _ (le_max_left _ _)⟩
  have htpos : 0 < t := by linarith
  have hpos : 0 < 1/t := one_div_pos.mpr htpos
  have hle : 1/t ≤ 1 := by rw [div_le_one htpos]; linarith
  have hlo := overlap_lower (1/t) hpos hle
  have hhi := bound 0 1 (1/t) hpos hle
  rw [dsq_lin] at hhi
  have hs : F 0 / (1/t) ^ C₁ * Real.exp (-C₂ * 1 / (1/t)) =
      F 0 * (t ^ C₁ * Real.exp (-C₂ * t)) := by
    rw [Real.div_rpow (by norm_num) (le_of_lt htpos)]
    simp [Real.rpow_one, div_eq_mul_inv]
    ring
  rw [hs] at hhi
  have hp : t ^ (C₁ + 1) = t ^ C₁ * t := by rw [Real.rpow_add htpos, Real.rpow_one]
  rw [hp] at htlt
  have hbound : (1 / t) / 2 ≤ F 0 * (t ^ C₁ * Real.exp (-C₂ * t)) := hlo.trans hhi
  have hmul := mul_le_mul_of_nonneg_right hbound (le_of_lt htpos)
  have hid : (1 / t) / 2 * t = (1 : ℝ)/2 := by field_simp
  rw [hid] at hmul
  have hsame : F 0 * (t ^ C₁ * Real.exp (-C₂ * t)) * t =
      F 0 * (t ^ C₁ * t * Real.exp (-C₂ * t)) := by ring
  rw [hsame] at hmul
  linarith

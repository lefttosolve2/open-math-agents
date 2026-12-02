import OMAStatements.S_arxiv_2103_15249
import Mathlib

namespace OMA.S_arxiv_2103_15249

open Real

private lemma sin_sq_cos_pow_integral (n : ℕ) :
    ∫ x in (0 : ℝ)..(π / 2), sin x ^ 2 * cos x ^ n =
      (1 / ((n : ℝ) + 2)) * ∫ x in (0 : ℝ)..(π / 2), cos x ^ n := by
  let u : ℝ → ℝ := fun x => sin x
  let u' : ℝ → ℝ := fun x => cos x
  let v : ℝ → ℝ := fun x => -(cos x ^ (n + 1)) / ((n : ℝ) + 1)
  let v' : ℝ → ℝ := fun x => sin x * cos x ^ n
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) (π / 2), HasDerivAt u (u' x) x :=
    fun x _ => Real.hasDerivAt_sin x
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) (π / 2), HasDerivAt v (v' x) x := by
    intro x _
    have h1 : HasDerivAt (fun t => cos t ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * cos x ^ n * (-sin x)) x :=
      (Real.hasDerivAt_cos x).fun_pow (n + 1)
    have h2 := h1.neg.div_const ((n : ℝ) + 1)
    refine h2.congr_deriv ?_
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
    ring
  have hu'_int : IntervalIntegrable u' MeasureTheory.volume 0 (π / 2) :=
    Real.continuous_cos.intervalIntegrable _ _
  have hv'_int : IntervalIntegrable v' MeasureTheory.volume 0 (π / 2) :=
    (Real.continuous_sin.mul (Real.continuous_cos.pow n)).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have hbd : u (π / 2) * v (π / 2) - u 0 * v 0 = 0 := by
    simp [u, v, Real.cos_pi_div_two, Real.sin_zero]
  have hmul : (fun x => u x * v' x) = (fun x => sin x ^ 2 * cos x ^ n) := by
    ext x; dsimp [u, v']; ring
  have hrhs : ∫ x in (0 : ℝ)..(π / 2), u' x * v x =
      -(1 / ((n : ℝ) + 1)) * ∫ x in (0 : ℝ)..(π / 2), cos x ^ (n + 2) := by
    have hfun : (fun x => u' x * v x) = (fun x => -(1 / ((n : ℝ) + 1)) * cos x ^ (n + 2)) := by
      ext x; dsimp [u', v]; rw [pow_succ, pow_succ]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hmul, hbd, hrhs] at hibp
  have hsplit : ∫ x in (0 : ℝ)..(π / 2), sin x ^ 2 * cos x ^ n =
      (∫ x in (0 : ℝ)..(π / 2), cos x ^ n) - ∫ x in (0 : ℝ)..(π / 2), cos x ^ (n + 2) := by
    have hfun : (fun x => sin x ^ 2 * cos x ^ n) = (fun x => cos x ^ n - cos x ^ (n + 2)) := by
      ext x
      have hsc := Real.sin_sq_add_cos_sq x
      rw [show cos x ^ (n + 2) = cos x ^ 2 * cos x ^ n by rw [pow_add]; ring]
      linear_combination cos x ^ n * hsc
    rw [hfun, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x => cos x ^ n).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x => cos x ^ (n + 2)).intervalIntegrable _ _)]
  set I := ∫ x in (0 : ℝ)..(π / 2), cos x ^ n
  set J := ∫ x in (0 : ℝ)..(π / 2), cos x ^ (n + 2)
  have h1 : I - J = (1 / ((n : ℝ) + 1)) * J := by linarith [hibp, hsplit]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hIJ : ((n : ℝ) + 1) * (I - J) = J := by
    have := congrArg (fun z => ((n : ℝ) + 1) * z) h1
    rw [← mul_assoc, mul_one_div_cancel hn1, one_mul] at this
    exact this
  rw [hsplit]
  field_simp [hn2]
  linarith

private lemma cos_pow_integral_pos (n : ℕ) :
    0 < ∫ x in (0 : ℝ)..(π / 2), cos x ^ n := by
  apply intervalIntegral.integral_pos (by linarith [Real.pi_pos])
    (Real.continuous_cos.pow n).continuousOn
  · intro x hx
    exact pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩) n
  · refine ⟨0, ⟨le_rfl, by linarith [Real.pi_pos]⟩, ?_⟩
    simp

private lemma symm_int_den (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, sin θ ^ n = 2 * ∫ u in (0 : ℝ)..(π / 2), cos u ^ n := by
  have hi1 : IntervalIntegrable (fun θ => sin θ ^ n) MeasureTheory.volume 0 (π / 2) :=
    (Real.continuous_sin.pow n).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => sin θ ^ n) MeasureTheory.volume (π / 2) π :=
    (Real.continuous_sin.pow n).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hleft : ∫ θ in (0 : ℝ)..(π / 2), sin θ ^ n = ∫ u in (0 : ℝ)..(π / 2), cos u ^ n := by
    have h := intervalIntegral.integral_comp_sub_left (fun u => cos u ^ n) (π / 2)
      (a := 0) (b := π / 2)
    simp only [sub_self, sub_zero, Real.cos_pi_div_two_sub] at h
    exact h
  have hright : ∫ θ in (π / 2)..π, sin θ ^ n = ∫ u in (0 : ℝ)..(π / 2), cos u ^ n := by
    have h := intervalIntegral.integral_comp_add_right (fun u => cos u ^ n) (-(π / 2))
      (a := π / 2) (b := π)
    have h1 : π / 2 + -(π / 2) = 0 := by ring
    have h2 : π + -(π / 2) = π / 2 := by ring
    rw [h1, h2] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [show θ + -(π / 2) = θ - π / 2 by ring, Real.cos_sub_pi_div_two]
  rw [hleft, hright]; ring

private lemma symm_int_num (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ n =
      2 / (4 * π ^ 2) * ∫ u in (0 : ℝ)..(π / 2), u ^ 2 * cos u ^ n := by
  have hfac : (fun θ => ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ n) =
      (fun θ => (1 / (4 * π ^ 2)) * ((π / 2 - θ) ^ 2 * sin θ ^ n)) := by
    ext θ; ring
  rw [hfac, intervalIntegral.integral_const_mul]
  have hcont : Continuous (fun θ => (π / 2 - θ) ^ 2 * sin θ ^ n) :=
    ((continuous_const.sub continuous_id).pow 2).mul (Real.continuous_sin.pow n)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (π / 2))
    (hcont.intervalIntegrable (π / 2) π)]
  have hleft : ∫ θ in (0 : ℝ)..(π / 2), (π / 2 - θ) ^ 2 * sin θ ^ n =
      ∫ u in (0 : ℝ)..(π / 2), u ^ 2 * cos u ^ n := by
    have h := intervalIntegral.integral_comp_sub_left (fun u => u ^ 2 * cos u ^ n) (π / 2)
      (a := 0) (b := π / 2)
    simp only [sub_self, sub_zero, Real.cos_pi_div_two_sub] at h
    exact h
  have hright : ∫ θ in (π / 2)..π, (π / 2 - θ) ^ 2 * sin θ ^ n =
      ∫ u in (0 : ℝ)..(π / 2), u ^ 2 * cos u ^ n := by
    have h := intervalIntegral.integral_comp_add_right (fun u => u ^ 2 * cos u ^ n) (-(π / 2))
      (a := π / 2) (b := π)
    have h1 : π / 2 + -(π / 2) = 0 := by ring
    have h2 : π + -(π / 2) = π / 2 := by ring
    rw [h1, h2] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [show θ + -(π / 2) = θ - π / 2 by ring, Real.cos_sub_pi_div_two,
      show (π / 2 - θ) ^ 2 = (θ - π / 2) ^ 2 by ring]
  rw [hleft, hright]; ring

private theorem main_proof (d : ℕ) (hd : 2 ≤ d) :
    1 / (4 * π ^ 2 * d) ≤
        (1 / ∫ θ in (0)..π, sin θ ^ (d - 2)) *
          ∫ θ in (0)..π, ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ (d - 2) ∧
      (1 / ∫ θ in (0)..π, sin θ ^ (d - 2)) *
          ∫ θ in (0)..π, ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ (d - 2) ≤
        1 / (16 * d) := by
  set n := d - 2
  have hd_eq : (d : ℝ) = (n : ℝ) + 2 := by
    have : d = n + 2 := by omega
    exact_mod_cast this
  rw [symm_int_den n, symm_int_num n]
  have hIpos : 0 < ∫ u in (0 : ℝ)..(π / 2), cos u ^ n := cos_pow_integral_pos n
  have hpi : 0 < π := Real.pi_pos
  have hlo : ∫ u in (0 : ℝ)..(π / 2), sin u ^ 2 * cos u ^ n ≤
      ∫ u in (0 : ℝ)..(π / 2), u ^ 2 * cos u ^ n := by
    apply intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun u => sin u ^ 2 * cos u ^ n).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u => u ^ 2 * cos u ^ n).intervalIntegrable _ _)
    intro u hu
    have hsin_nn : 0 ≤ sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2])
    have hcos_nn : 0 ≤ cos u ^ n := pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], hu.2⟩) n
    have hsu : sin u ≤ u := Real.sin_le hu.1
    exact mul_le_mul_of_nonneg_right (by nlinarith) hcos_nn
  have hhi : ∫ u in (0 : ℝ)..(π / 2), u ^ 2 * cos u ^ n ≤
      (π / 2) ^ 2 * ∫ u in (0 : ℝ)..(π / 2), sin u ^ 2 * cos u ^ n := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun u => u ^ 2 * cos u ^ n).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u => (π / 2) ^ 2 * (sin u ^ 2 * cos u ^ n)).intervalIntegrable _ _)
    intro u hu
    have hcos_nn : 0 ≤ cos u ^ n := pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], hu.2⟩) n
    have hjord : 2 / π * u ≤ sin u := Real.mul_le_sin hu.1 hu.2
    have hule : u ≤ (π / 2) * sin u := by
      have := mul_le_mul_of_nonneg_left hjord (show 0 ≤ π / 2 by positivity)
      have hcancel : π / 2 * (2 / π * u) = u := by field_simp [hpi.ne']
      linarith
    have hsq : u ^ 2 ≤ (π / 2) ^ 2 * sin u ^ 2 := by nlinarith [hu.1]
    have := mul_le_mul_of_nonneg_right hsq hcos_nn
    linarith
  rw [sin_sq_cos_pow_integral n] at hlo hhi
  set I := ∫ u in (0 : ℝ)..(π / 2), cos u ^ n
  set M := ∫ u in (0 : ℝ)..(π / 2), u ^ 2 * cos u ^ n
  have hscale : (1 / (2 * I)) * (2 / (4 * π ^ 2) * M) = M / (4 * π ^ 2 * I) := by
    field_simp [hIpos.ne', hpi.ne']
  rw [hscale, hd_eq]
  have hdpos : 0 < (n : ℝ) + 2 := by positivity
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : I ≤ ((n : ℝ) + 2) * M := by
      have := mul_le_mul_of_nonneg_left hlo hdpos.le
      have hcancel : ((n : ℝ) + 2) * (1 / ((n : ℝ) + 2) * I) = I := by field_simp [hdpos.ne']
      linarith
    nlinarith [sq_pos_of_pos hpi]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : ((n : ℝ) + 2) * M ≤ (π / 2) ^ 2 * I := by
      have := mul_le_mul_of_nonneg_left hhi hdpos.le
      have hcancel : ((n : ℝ) + 2) * ((π / 2) ^ 2 * (1 / ((n : ℝ) + 2) * I)) = (π / 2) ^ 2 * I := by
        field_simp [hdpos.ne']
      linarith
    nlinarith [sq_pos_of_pos hpi]

end OMA.S_arxiv_2103_15249

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15249.main := OMA.S_arxiv_2103_15249.main_proof

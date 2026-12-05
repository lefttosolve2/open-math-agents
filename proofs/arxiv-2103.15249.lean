import OMAStatements.S_arxiv_2103_15249
import Mathlib

open OMA.S_arxiv_2103_15249

namespace OMA.P_arxiv_2103_15249

open Real

/-- `∫₀^π cos² θ sin^n θ dθ = (∫₀^π sin^n θ dθ) / (n + 2)`. -/
theorem integral_cos_sq_mul (n : ℕ) :
    ∫ θ in (0)..π, cos θ ^ 2 * sin θ ^ n = (∫ θ in (0)..π, sin θ ^ n) / (n + 2) := by
  have e : ∀ θ : ℝ, cos θ ^ 2 * sin θ ^ n = sin θ ^ n - sin θ ^ (n + 2) := by
    intro θ
    rw [cos_sq']
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun θ => sin θ ^ n).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ => sin θ ^ (n + 2)).intervalIntegrable _ _), integral_sin_pow]
  simp only [sin_zero, sin_pi, zero_pow (Nat.succ_ne_zero n), zero_mul, sub_zero, zero_div,
    zero_add]
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Jordan-type bounds: for `θ ∈ [0, π]`, `cos² θ ≤ (π/2 − θ)² ≤ (π/2)² cos² θ`. -/
theorem sq_bounds (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    cos θ ^ 2 ≤ (π / 2 - θ) ^ 2 ∧ (π / 2 - θ) ^ 2 ≤ (π / 2) ^ 2 * cos θ ^ 2 := by
  have hc : cos θ = sin (π / 2 - θ) := (sin_pi_div_two_sub θ).symm
  set u := π / 2 - θ with hu
  rw [hc]
  constructor
  · exact sq_le_sq.mpr (abs_sin_le_abs)
  · have hpi := pi_pos
    have key : 2 / π * |u| ≤ |sin u| := by
      rcases le_total 0 u with h | h
      · rw [abs_of_nonneg h]
        have := mul_le_sin h (by rw [hu]; linarith)
        exact this.trans (le_abs_self _)
      · have := mul_le_sin (neg_nonneg.mpr h) (by rw [hu]; linarith)
        rw [abs_of_nonpos h, sin_neg] at *
        exact this.trans (neg_le_abs _)
    have key2 : (2 / π * |u|) ^ 2 ≤ |sin u| ^ 2 :=
      pow_le_pow_left₀ (by positivity) key 2
    rw [mul_pow, sq_abs, sq_abs] at key2
    have : (π / 2) ^ 2 * (2 / π) ^ 2 = 1 := by field_simp
    calc u ^ 2 = (π / 2) ^ 2 * ((2 / π) ^ 2 * u ^ 2) := by rw [← mul_assoc, this, one_mul]
      _ ≤ (π / 2) ^ 2 * sin u ^ 2 := by gcongr

end OMA.P_arxiv_2103_15249

open OMA.P_arxiv_2103_15249 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15249.main := by
  intro d hd
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hpi := Real.pi_pos
  set Z := ∫ θ in (0)..Real.pi, Real.sin θ ^ n with hZ
  have hZpos : 0 < Z := integral_sin_pow_pos n
  have hI := integral_cos_sq_mul n
  rw [← hZ] at hI
  have hint1 : IntervalIntegrable
      (fun θ => ((Real.pi / 2 - θ) / (2 * Real.pi)) ^ 2 * Real.sin θ ^ n) MeasureTheory.volume
      0 Real.pi := by
    apply Continuous.intervalIntegrable; fun_prop
  have hint2 : IntervalIntegrable (fun θ => Real.cos θ ^ 2 * Real.sin θ ^ n)
      MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable; fun_prop
  have hs : ∀ θ ∈ Set.Icc 0 Real.pi, 0 ≤ Real.sin θ ^ n := fun θ hθ =>
    pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) n
  -- lower bound of the integral
  have hlow : (1 / (4 * Real.pi ^ 2)) * (Z / (n + 2)) ≤
      ∫ θ in (0)..Real.pi, ((Real.pi / 2 - θ) / (2 * Real.pi)) ^ 2 * Real.sin θ ^ n := by
    rw [← hI, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hpi.le (hint2.const_mul _) hint1 (fun θ hθ => ?_)
    have hb := (sq_bounds θ hθ.1 hθ.2).1
    have : 1 / (4 * Real.pi ^ 2) * (Real.cos θ ^ 2 * Real.sin θ ^ n) =
        (Real.cos θ ^ 2 / (4 * Real.pi ^ 2)) * Real.sin θ ^ n := by ring
    rw [this, div_pow, mul_pow]
    gcongr
    · exact hs θ hθ
    · norm_num
  -- upper bound of the integral
  have hup : ∫ θ in (0)..Real.pi, ((Real.pi / 2 - θ) / (2 * Real.pi)) ^ 2 * Real.sin θ ^ n ≤
      (1 / 16) * (Z / (n + 2)) := by
    rw [← hI, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hpi.le hint1 (hint2.const_mul _) (fun θ hθ => ?_)
    have hb := (sq_bounds θ hθ.1 hθ.2).2
    have e1 : ((Real.pi / 2 - θ) / (2 * Real.pi)) ^ 2 =
        (Real.pi / 2 - θ) ^ 2 / (4 * Real.pi ^ 2) := by ring
    have e2 : 1 / 16 * (Real.cos θ ^ 2 * Real.sin θ ^ n) =
        ((Real.pi / 2) ^ 2 * Real.cos θ ^ 2) / (4 * Real.pi ^ 2) * Real.sin θ ^ n := by
      field_simp; ring
    rw [e1, e2]
    gcongr
    exact hs θ hθ
  push_cast
  constructor
  · calc 1 / (4 * Real.pi ^ 2 * ((n : ℝ) + 2))
          = 1 / Z * ((1 / (4 * Real.pi ^ 2)) * (Z / (n + 2))) := by field_simp
      _ ≤ _ := by gcongr
  · calc _ ≤ 1 / Z * ((1 / 16) * (Z / (n + 2))) := by gcongr
      _ = 1 / (16 * ((n : ℝ) + 2)) := by field_simp

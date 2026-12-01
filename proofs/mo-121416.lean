import OMAStatements.S_mo_121416
import Mathlib

open OMA.S_mo_121416

/-!
No absolute constant exists. Given `C ≥ 0`, put `δ = 1 / (8 (C + 1))`, `q = 1 - 4 δ^2 < 1`, and pick
`k` with `q ^ k < 1 / (4 (C + 1))`. The polynomial `f z = (1 - 4 z^2) ^ k` is entire of exponential
type (`|f z| ≤ 9 ^ k e ^ (k |z|)`), `f 0 = 1`, and on `[-1/2, 1/2]` one has `|f x| ≤ 1`, and
`|f x| ≤ q ^ k` when `|x| ≥ δ`. So the integral over `[-1/2, 1/2]` is at most `q ^ k + 2 δ`, and
`C` times it is below `C / (2 (C + 1)) < 1 = |f 0|`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121416.main) := by
  rintro ⟨C, hC0, hC⟩
  set δ : ℝ := 1 / (8 * (C + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 8 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set q : ℝ := 1 - 4 * δ ^ 2 with hq
  have hq0 : 0 ≤ q := by nlinarith
  have hq1 : q < 1 := by nlinarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 / (4 * (C + 1)) by positivity) hq1
  set f : ℂ → ℂ := fun z => (1 - 4 * z ^ 2) ^ k with hf
  have hent : EntireExponentialType f := by
    refine ⟨fun z => by fun_prop, 9 ^ k, k, by positivity, by positivity, fun z => ?_⟩
    have h1 : ‖(1 : ℂ) - 4 * z ^ 2‖ ≤ 9 * Real.exp ‖z‖ := by
      have := Real.quadratic_le_exp_of_nonneg (norm_nonneg z)
      calc ‖(1 : ℂ) - 4 * z ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖4 * z ^ 2‖ := norm_sub_le _ _
        _ = 1 + 4 * ‖z‖ ^ 2 := by simp [norm_pow]
        _ ≤ 9 * Real.exp ‖z‖ := by nlinarith [norm_nonneg z, Real.add_one_le_exp ‖z‖]
    calc ‖f z‖ = ‖(1 : ℂ) - 4 * z ^ 2‖ ^ k := by simp [hf, norm_pow]
      _ ≤ (9 * Real.exp ‖z‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) h1 k
      _ = 9 ^ k * Real.exp ((k : ℝ) * ‖z‖) := by
          rw [mul_pow, ← Real.exp_nat_mul]
  have hnorm : ∀ x : ℝ, ‖f (x : ℂ)‖ = |1 - 4 * x ^ 2| ^ k := by
    intro x
    rw [hf]
    simp only
    rw [show ((1 : ℂ) - 4 * (x : ℂ) ^ 2) = ((1 - 4 * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have h0 := hC f hent 0
  have hf0 : ‖f ((0 : ℝ) : ℂ)‖ = 1 := by rw [hnorm]; simp
  rw [hf0] at h0
  simp only [zero_sub, zero_add] at h0
  have hfun : (fun x : ℝ => ‖f (x : ℂ)‖) = fun x => |1 - 4 * x ^ 2| ^ k := funext hnorm
  rw [hfun] at h0
  have hcont : Continuous (fun x : ℝ => |1 - 4 * x ^ 2| ^ k) := by fun_prop
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => |1 - 4 * x ^ 2| ^ k) MeasureTheory.volume a b :=
    fun a b => hcont.intervalIntegrable a b
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hii (-(1/2)) (-δ)) (hii (-δ) (1/2))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hii (-δ) δ) (hii δ (1/2))
  have hout : ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 / 2 → |1 - 4 * x ^ 2| ^ k ≤ q ^ k := by
    intro x h1 h2
    have hx2 : δ ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ hδ0.le h1 2
    have hx3 : x ^ 2 ≤ 1 / 4 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    rw [abs_of_nonneg (by linarith)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) k
  have hin : ∀ x : ℝ, |x| ≤ 1 / 2 → |1 - 4 * x ^ 2| ^ k ≤ 1 := by
    intro x h2
    have hx3 : x ^ 2 ≤ 1 / 4 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    rw [abs_of_nonneg (by linarith)]
    exact pow_le_one₀ (by linarith) (by nlinarith [sq_nonneg x])
  have b1 : ∫ x in (-(1/2):ℝ)..(-δ), |1 - 4 * x ^ 2| ^ k ≤ ∫ x in (-(1/2):ℝ)..(-δ), q ^ k :=
    intervalIntegral.integral_mono_on (by linarith) (hii _ _) intervalIntegrable_const
      (fun x hx => hout x (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2])
        (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.1]))
  have b2 : ∫ x in (-δ)..δ, |1 - 4 * x ^ 2| ^ k ≤ ∫ x in (-δ)..δ, (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) (hii _ _) intervalIntegrable_const
      (fun x hx => hin x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  have b3 : ∫ x in δ..(1/2:ℝ), |1 - 4 * x ^ 2| ^ k ≤ ∫ x in δ..(1/2:ℝ), q ^ k :=
    intervalIntegral.integral_mono_on (by linarith) (hii _ _) intervalIntegrable_const
      (fun x hx => hout x (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1])
        (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2]))
  simp only [intervalIntegral.integral_const, smul_eq_mul] at b1 b2 b3
  have hI : ∫ x in (-(1/2):ℝ)..(1/2), |1 - 4 * x ^ 2| ^ k ≤ q ^ k + 2 * δ := by
    rw [← hsplit, ← hsplit2]
    have hqk : 0 ≤ q ^ k := pow_nonneg hq0 k
    nlinarith
  have hfin : C * (q ^ k + 2 * δ) < 1 := by
    have e1 : C * (q ^ k + 2 * δ) ≤ C * (1 / (4 * (C + 1)) + 1 / (4 * (C + 1))) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      have : 2 * δ = 1 / (4 * (C + 1)) := by rw [hδ]; field_simp; ring
      linarith
    have e2 : C * (1 / (4 * (C + 1)) + 1 / (4 * (C + 1))) < 1 := by
      rw [show C * (1 / (4 * (C + 1)) + 1 / (4 * (C + 1))) = C / (2 * (C + 1)) by
        field_simp; ring, div_lt_one (by positivity)]
      linarith
    linarith
  have := mul_le_mul_of_nonneg_left hI hC0
  have h0' : (1 : ℝ) ≤ C * ∫ x in (-(1/2):ℝ)..(1/2), |1 - 4 * x ^ 2| ^ k := by
    convert h0 using 3
  linarith

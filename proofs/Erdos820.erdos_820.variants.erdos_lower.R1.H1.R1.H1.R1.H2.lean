import OMAReductions.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1

-- Step Erdos820.erdos_820.variants.erdos_lower.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos820.erdos_820.variants.erdos_lower.R1.H1.R1.H1.R1
-- Credit: @semyonfox
-- H2 := ∀ᶠ y : ℕ in atTop, (y : ℝ) ≤ 2 * ∑ p ∈ Nat.primesLE y, Real.log p
-- Chebyshev's lower bound from Mathlib's Chebyshev.theta_ge, theta(n) ≥ n log 2 - log(n+1) - 2 √n log n,
-- with the error terms absorbed because √x log x = o(x).

open Filter Asymptotics

lemma sqrt_log_isLittleO :
    (fun x : ℝ => 1 + 3 * (Real.sqrt x * Real.log x)) =o[atTop] (fun x : ℝ => x) := by
  have h1 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 2)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have h2 : (fun x : ℝ => Real.sqrt x * Real.log x) =o[atTop]
      (fun x : ℝ => Real.sqrt x * x ^ ((1 : ℝ) / 2)) :=
    (isBigO_refl (fun x : ℝ => Real.sqrt x) atTop).mul_isLittleO h1
  have h3 : (fun x : ℝ => Real.sqrt x * Real.log x) =o[atTop] (fun x : ℝ => x) := by
    refine h2.congr' (EventuallyEq.refl _ _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hx]
  have h4 : (fun _ : ℝ => (1 : ℝ)) =o[atTop] (fun x : ℝ => x) := isLittleO_const_id_atTop (1 : ℝ)
  exact h4.add (h3.const_mul_left 3)

theorem OMA.solution : OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1.H2 := by
  have hb := (sqrt_log_isLittleO.bound (c := 19 / 100) (by norm_num))
  have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hb
  filter_upwards [hN, eventually_ge_atTop 1] with y hy hy1
  have hθ := Chebyshev.theta_ge y
  rw [Chebyshev.theta_eq_sum_primesLE, Nat.floor_natCast] at hθ
  have y1 : (1 : ℝ) ≤ y := by exact_mod_cast hy1
  have y0 : (0 : ℝ) ≤ y := by linarith
  have hl0 : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg y1
  have hs1 : 1 ≤ Real.sqrt (y : ℝ) := by rw [Real.one_le_sqrt]; exact y1
  have hlog1 : Real.log ((y : ℝ) + 1) ≤ 1 + Real.sqrt y * Real.log y := by
    have a : Real.log ((y : ℝ) + 1) ≤ Real.log (2 * y) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at a
    have b : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hn : 0 ≤ 1 + 3 * (Real.sqrt (y : ℝ) * Real.log y) := by positivity
  rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg y0] at hy
  have l2 := Real.log_two_gt_d9
  nlinarith

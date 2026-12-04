import OMAStatements.S_mo_296708
import Mathlib

theorem OMA.S_mo_296708_e (x y : ℝ) :
    ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ ≤ |x - y| := by
  have h : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      Complex.exp (Complex.I * y) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    push_cast
    ring_nf
  rw [h, norm_mul]
  have h1 : ‖Complex.exp (Complex.I * y)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I y
  rw [h1, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)
  rwa [Real.norm_eq_abs] at this

theorem OMA.solution : type_of% @OMA.S_mo_296708.main := by
  intro X N _
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  refine ⟨fun j => ?_, ?_⟩
  · rw [ZMod.dft_apply]
    simp only [OMA.S_mo_296708.coefficients, OMA.S_mo_296708.expSum, Finset.smul_sum, smul_ite,
      smul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, smul_eq_mul]
    have h1 : -((n : ZMod N) * -(j : ZMod N)) = (((n * j : ℕ) : ℤ) : ZMod N) := by
      push_cast; ring
    rw [h1, ZMod.stdAddChar_coe]
    have h2 : Complex.exp (2 * Real.pi * Complex.I * (((n * j : ℕ) : ℤ) : ℂ) / N) =
        Complex.exp (Complex.I * ((2 * Real.pi * n * ((j : ℝ) / N) : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [h2, mul_comm]
  · set g : ℝ → ℝ := fun t => ‖OMA.S_mo_296708.expSum X t‖ with hg
    set L := OMA.S_mo_296708.slopeBound X with hL
    have hL0 : 0 ≤ L := Finset.sum_nonneg (fun n _ => mul_nonneg (abs_nonneg _) (by positivity))
    have hcont : Continuous g := by
      simp only [hg, OMA.S_mo_296708.expSum]; fun_prop
    have hLip : ∀ s t, |g t - g s| ≤ L * |t - s| := by
      intro s t
      have hterm : ∀ n : ℕ, ‖(↑(ArithmeticFunction.vonMangoldt n) : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * n * t : ℝ) : ℂ)) -
          (↑(ArithmeticFunction.vonMangoldt n) : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * n * s : ℝ) : ℂ))‖ ≤
          |ArithmeticFunction.vonMangoldt n| * (2 * Real.pi * n) * |t - s| := by
        intro n
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h3 := OMA.S_mo_296708_e (2 * Real.pi * n * t) (2 * Real.pi * n * s)
        have h4 : |2 * Real.pi * n * t - 2 * Real.pi * n * s| = 2 * Real.pi * n * |t - s| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        rw [h4] at h3
        calc _ ≤ |ArithmeticFunction.vonMangoldt n| * (2 * Real.pi * n * |t - s|) :=
              mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
          _ = _ := by ring
      refine (abs_norm_sub_norm_le _ _).trans ?_
      simp only [OMA.S_mo_296708.expSum, hL, OMA.S_mo_296708.slopeBound]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => hterm n))
    have ha : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) / N - (j : ℝ) / N = 1 / N := by
      intro j; push_cast; ring
    have hsplit : (∫ t in (0:ℝ)..1, g t) =
        ∑ j ∈ Finset.range N, ∫ t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N), g t := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ) / N)
        (fun k _ => hcont.intervalIntegrable _ _)]
      simp [hN.ne']
    have hpiece : ∀ j : ℕ, |(∫ t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N), g t) -
        g ((j : ℝ) / N) / N| ≤ L / N * (1 / N) := by
      intro j
      have hc : (∫ t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N), g ((j : ℝ) / N)) =
          g ((j : ℝ) / N) / N := by
        rw [intervalIntegral.integral_const, ha, smul_eq_mul]; ring
      rw [← hc, ← intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
        intervalIntegrable_const]
      have hle : (j : ℝ) / N ≤ ((j + 1 : ℕ) : ℝ) / N := by
        have := ha j
        have : (0:ℝ) < 1 / N := by positivity
        linarith
      have := intervalIntegral.norm_integral_le_of_norm_le_const (C := L / N)
        (f := fun t => g t - g ((j : ℝ) / N)) (a := (j : ℝ) / N) (b := ((j + 1 : ℕ) : ℝ) / N) ?_
      · rw [ha, abs_of_pos (by positivity)] at this
        simpa [Real.norm_eq_abs] using this
      · intro x hx
        rw [Set.uIoc_of_le hle] at hx
        rw [Real.norm_eq_abs]
        have h5 : |x - (j : ℝ) / N| ≤ 1 / N := by
          rw [abs_of_nonneg (by linarith [hx.1])]
          linarith [hx.2, ha j]
        calc |g x - g ((j : ℝ) / N)| ≤ L * |x - (j : ℝ) / N| := hLip _ _
          _ ≤ L * (1 / N) := mul_le_mul_of_nonneg_left h5 hL0
          _ = L / N := by ring
    rw [hsplit, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun j _ => hpiece j)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp

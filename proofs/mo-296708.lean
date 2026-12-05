import OMAStatements.S_mo_296708
import Mathlib

lemma oma_exp_lip (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))
      = Complex.exp ((b : ℂ) * Complex.I)
        * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, mul_comm (b : ℂ) Complex.I]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq (Real.norm_eq_abs _))

lemma oma_expSum_lip (X : ℕ) (s t : ℝ) :
    ‖OMA.S_mo_296708.expSum X s - OMA.S_mo_296708.expSum X t‖
      ≤ OMA.S_mo_296708.slopeBound X * |s - t| := by
  unfold OMA.S_mo_296708.expSum OMA.S_mo_296708.slopeBound
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_assoc |ArithmeticFunction.vonMangoldt n|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (ArithmeticFunction.vonMangoldt n))
  refine (oma_exp_lip _ _).trans (le_of_eq ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]

lemma oma_riemann (g : ℝ → ℝ) (K : ℝ) (hcont : Continuous g)
    (hlip : ∀ s t, |g s - g t| ≤ K * |s - t|) (N : ℕ) (hN0 : 0 < N) :
    |(∫ t in (0 : ℝ)..1, g t) - (∑ j ∈ Finset.range N, g ((j : ℝ) / N)) / N| ≤ K / N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hK0 : 0 ≤ K := by
    have h := hlip 0 1
    rw [zero_sub, abs_neg, abs_one, mul_one] at h
    exact (abs_nonneg _).trans h
  have h1 : ∫ t in (0 : ℝ)..1, g t
      = ∑ j ∈ Finset.range N, ∫ t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N), g t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) / N)
      (fun k _ => hcont.intervalIntegrable _ _)]
    simp [hN.ne']
  have h2 : (∑ j ∈ Finset.range N, g ((j : ℝ) / N)) / N
      = ∑ j ∈ Finset.range N,
          ∫ _t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N), g ((j : ℝ) / N) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    push_cast
    field_simp
    ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h3 : ∀ j ∈ Finset.range N,
      |(∫ t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N), g t)
          - ∫ _t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N), g ((j : ℝ) / N)|
        ≤ K / N * (1 / N) := by
    intro j _
    rw [← intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    have hw : ((j + 1 : ℕ) : ℝ) / N - (j : ℝ) / N = 1 / N := by
      push_cast
      ring
    have hpos : (0 : ℝ) ≤ 1 / N := by positivity
    have hle : (j : ℝ) / N ≤ ((j + 1 : ℕ) : ℝ) / N := by linarith
    have hb : ‖∫ t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N), (g t - g ((j : ℝ) / N))‖
        ≤ K / N * |((j + 1 : ℕ) : ℝ) / N - (j : ℝ) / N| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le hle] at hx
      rw [Real.norm_eq_abs]
      refine (hlip _ _).trans ?_
      have hx1 : |x - (j : ℝ) / N| ≤ 1 / N := by
        rw [abs_le]
        constructor
        · linarith [hx.1]
        · linarith [hx.2]
      calc K * |x - (j : ℝ) / N| ≤ K * (1 / N) := mul_le_mul_of_nonneg_left hx1 hK0
        _ = K / N := by ring
    rw [hw, abs_of_nonneg hpos, Real.norm_eq_abs] at hb
    exact hb
  refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_296708.main := by
  intro X N _
  refine ⟨fun j => ?_, ?_⟩
  · rw [ZMod.dft_apply]
    unfold OMA.S_mo_296708.coefficients OMA.S_mo_296708.expSum
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [mul_comm]
    congr 1
    have hjn : -((n : ZMod N) * -(j : ZMod N)) = (((n * j : ℕ) : ℤ) : ZMod N) := by
      push_cast
      ring
    rw [hjn, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  · have hcont : Continuous fun t : ℝ => ‖OMA.S_mo_296708.expSum X t‖ := by
      unfold OMA.S_mo_296708.expSum
      fun_prop
    exact oma_riemann (fun t : ℝ => ‖OMA.S_mo_296708.expSum X t‖) (OMA.S_mo_296708.slopeBound X)
      hcont (fun s t => (abs_norm_sub_norm_le _ _).trans (oma_expSum_lip X s t)) N
      (Nat.pos_of_ne_zero (NeZero.ne N))

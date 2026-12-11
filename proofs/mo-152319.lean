import OMAStatements.S_mo_152319
import Mathlib

theorem OMA.sp276_pw (p u : ℝ) (hp : p ≠ 0) (hu : 0 ≤ u) : u ^ p = u ^ (p - 1) * u := by
  conv_lhs => rw [show p = (p - 1) + 1 by ring]
  rw [Real.rpow_add' hu (by simpa using hp), Real.rpow_one]

theorem OMA.sp276_I1 (a b x y : ℝ) (ha : 1 < a) (hb : 1 < b) (hxy : y ≤ x) :
    ∫ s in y..x, (s - y) ^ (a + b - 1) * (b * s + a * y) =
      b * (x - y) ^ (a + b + 1) / (a + b + 1) + y * (x - y) ^ (a + b) := by
  have hF : ∀ s ∈ Set.uIcc y x, HasDerivAt
      (fun s => b * (s - y) ^ (a + b + 1) / (a + b + 1) + y * (s - y) ^ (a + b))
      ((s - y) ^ (a + b - 1) * (b * s + a * y)) s := by
    intro s hs
    rw [Set.uIcc_of_le hxy] at hs
    have hs0 : 0 ≤ s - y := by linarith [hs.1]
    have h1 := (((hasDerivAt_id s).sub_const y).rpow_const (p := a + b + 1)
      (Or.inr (by linarith))).const_mul b
    have h2 := (((hasDerivAt_id s).sub_const y).rpow_const (p := a + b)
      (Or.inr (by linarith))).const_mul y
    have h3 := (h1.div_const (a + b + 1)).add h2
    refine h3.congr_deriv ?_
    simp only [id]
    rw [show a + b + 1 - 1 = a + b by ring, OMA.sp276_pw (a + b) (s - y) (by linarith) hs0]
    field_simp
    ring
  have hc : Continuous (fun s => (s - y) ^ (a + b - 1) * (b * s + a * y)) := by
    apply Continuous.mul
    · exact (continuous_id.sub continuous_const).rpow_const (fun _ => Or.inr (by linarith))
    · fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable _ _)]
  simp only [sub_self]
  rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
  ring

theorem OMA.sp276_I2 (a b x y : ℝ) (ha : 1 < a) (hb : 1 < b) (hxy : y ≤ x) :
    ∫ s in y..x, (x - s) ^ (a + b - 1) * (b * x + a * s) =
      x * (x - y) ^ (a + b) - a * (x - y) ^ (a + b + 1) / (a + b + 1) := by
  have hF : ∀ s ∈ Set.uIcc y x, HasDerivAt
      (fun s => a * (x - s) ^ (a + b + 1) / (a + b + 1) - x * (x - s) ^ (a + b))
      ((x - s) ^ (a + b - 1) * (b * x + a * s)) s := by
    intro s hs
    rw [Set.uIcc_of_le hxy] at hs
    have hs0 : 0 ≤ x - s := by linarith [hs.2]
    have h1 := (((hasDerivAt_id s).const_sub x).rpow_const (p := a + b + 1)
      (Or.inr (by linarith))).const_mul a
    have h2 := (((hasDerivAt_id s).const_sub x).rpow_const (p := a + b)
      (Or.inr (by linarith))).const_mul x
    have h3 := (h1.div_const (a + b + 1)).sub h2
    refine h3.congr_deriv ?_
    simp only [id]
    rw [show a + b + 1 - 1 = a + b by ring, OMA.sp276_pw (a + b) (x - s) (by linarith) hs0]
    field_simp
    ring
  have hc : Continuous (fun s => (x - s) ^ (a + b - 1) * (b * x + a * s)) := by
    apply Continuous.mul
    · exact (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by linarith))
    · fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable _ _)]
  simp only [sub_self]
  rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_152319.main := by
  intro a b ha hb
  refine ⟨fun x y => (x - y) ^ (a + b - 1) * (b * x + a * y), ?_, ?_, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    have h1 : ContDiff ℝ (1 : ℕ) (fun x : ℝ => x ^ (a + b - 1)) :=
      Real.contDiff_rpow_const_of_le (by push_cast; linarith)
    have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 - p.2) := by fun_prop
    have h3 : ContDiff ℝ 1 (fun p : ℝ × ℝ => b * p.1 + a * p.2) := by fun_prop
    exact (h1.comp h2).mul h3
  · intro x _ _
    simp [Real.zero_rpow (show a + b - 1 ≠ 0 by linarith)]
  · intro x y hy hxy hx
    simp only
    rw [OMA.sp276_I1 a b x y ha hb hxy, OMA.sp276_I2 a b x y ha hb hxy]
    rcases hxy.eq_or_lt with h | h
    · subst h
      simp [Real.zero_rpow (show a + b - 1 ≠ 0 by linarith)]
    · have hD : 0 < x - y := by linarith
      rw [OMA.sp276_pw (a + b + 1) (x - y) (by linarith) hD.le,
        show a + b + 1 - 1 = a + b by ring, OMA.sp276_pw (a + b) (x - y) (by linarith) hD.le]
      field_simp
      ring
  · rintro ⟨C, hC⟩
    have e1 := hC 1 0 le_rfl zero_le_one le_rfl
    have e2 := hC (1 / 2) 0 le_rfl (by norm_num) (by norm_num)
    simp only [sub_zero, Real.one_rpow, mul_zero, add_zero, mul_one, one_mul] at e1 e2
    have hpos : 0 < (1 / 2 : ℝ) ^ (a + b - 1) := Real.rpow_pos_of_pos (by norm_num) _
    rw [← e1] at e2
    have : b * (1 / 2) = b := by
      have := mul_left_cancel₀ hpos.ne' (e2.trans (mul_comm _ _))
      linarith
    linarith

import OMAStatements.S_mo_436138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436138.main := by
  rintro ⟨x, y⟩ hz ⟨u, v⟩
  simp only [OMA.S_mo_436138.p] at hz ⊢
  have hx : IsLocalMin (fun t : ℝ => (t ^ 2 - 1) ^ 2 + 4 * t ^ 2 * y ^ 2 + y ^ 4) x :=
    hz.comp_continuous (f := fun w : ℝ × ℝ => (w.1 ^ 2 - 1) ^ 2 + 4 * w.1 ^ 2 * w.2 ^ 2 + w.2 ^ 4)
      (g := fun t : ℝ => (t, y)) (by fun_prop)
  have hy : IsLocalMin (fun t : ℝ => (x ^ 2 - 1) ^ 2 + 4 * x ^ 2 * t ^ 2 + t ^ 4) y :=
    hz.comp_continuous (f := fun w : ℝ × ℝ => (w.1 ^ 2 - 1) ^ 2 + 4 * w.1 ^ 2 * w.2 ^ 2 + w.2 ^ 4)
      (g := fun t : ℝ => (x, t)) (by fun_prop)
  have dx : HasDerivAt (fun t : ℝ => (t ^ 2 - 1) ^ 2 + 4 * t ^ 2 * y ^ 2 + y ^ 4)
      (2 * (x ^ 2 - 1) * (2 * x) + 4 * (2 * x) * y ^ 2) x := by
    have h := ((((hasDerivAt_id x).pow 2).sub_const 1).pow 2).add
      ((((hasDerivAt_id x).pow 2).const_mul 4).mul_const (y ^ 2))
    have h2 := h.add_const (y ^ 4)
    exact (h2.congr_deriv (by simp only [id_eq, Pi.pow_apply]; push_cast; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [Pi.pow_apply])
  have dy : HasDerivAt (fun t : ℝ => (x ^ 2 - 1) ^ 2 + 4 * x ^ 2 * t ^ 2 + t ^ 4)
      (4 * x ^ 2 * (2 * y) + 4 * y ^ 3) y := by
    have h := ((((hasDerivAt_id y).pow 2).const_mul (4 * x ^ 2)).const_add ((x ^ 2 - 1) ^ 2)).add
      ((hasDerivAt_id y).pow 4)
    exact (h.congr_deriv (by simp only [id_eq]; push_cast; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [Pi.pow_apply])
  have ex := hx.hasDerivAt_eq_zero dx
  have ey := hy.hasDerivAt_eq_zero dy
  have hy0 : y = 0 := by
    have : y * (2 * x ^ 2 + y ^ 2) = 0 := by linear_combination ey / 4
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · have : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  subst hy0
  have : x * (x ^ 2 - 1) = 0 := by linear_combination ex / 4
  rcases mul_eq_zero.mp this with h | h
  · exfalso
    subst h
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hx
    set t := min (ε / 2) (1 / 2) with ht
    have t0 : 0 < t := lt_min (by linarith) (by norm_num)
    have t1 : t ≤ 1 / 2 := min_le_right _ _
    have t2 : t ≤ ε / 2 := min_le_left _ _
    have := hball (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos t0]; linarith)
    norm_num at this
    have tt : t ^ 2 ≤ 1 / 4 := by nlinarith
    rw [abs_of_neg (by nlinarith)] at this
    nlinarith [mul_pos t0 t0, mul_pos (mul_pos t0 t0) (mul_pos t0 t0)]
  · have : x ^ 2 = 1 := by linarith
    rw [this]
    nlinarith [sq_nonneg (u ^ 2 - 1), sq_nonneg (u * v), pow_two_nonneg (v ^ 2)]

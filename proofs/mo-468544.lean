import OMAStatements.S_mo_468544
import Mathlib

-- Problem: mo-468544
-- Upstream: https://mathoverflow.net/questions/468544
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_468544 in
theorem OMA.solution : type_of% @OMA.S_mo_468544.main := by
  intro g θ hg hs
  rintro ⟨x₀, E, u, h⟩
  set M : ℝ := ((11 / 16) * g * Real.cos θ - E + g * (a + c) * Real.cos θ) / (g * Real.sin θ) with hM
  obtain ⟨k, hk⟩ := exists_nat_gt (max x₀ M)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set x : ℝ := Real.pi / 4 + k * Real.pi with hx
  have hxk : (k : ℝ) ≤ x := by nlinarith
  have hx0 : x > x₀ := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hk) hxk
  have hxM : M < x := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hk) hxk
  have h2x : 2 * x = Real.pi / 2 + k * (2 * Real.pi) := by rw [hx]; ring
  have hsin : Real.sin (2 * x) = 1 := by
    rw [h2x, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hcos : Real.cos (2 * x) = 0 := by
    rw [h2x, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  have ha2 : a ^ 2 = 1 / 2 := by
    unfold a
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hapos : 0 < a := by unfold a; positivity
  have hc : c = 1 / 2 := rfl
  have hG : 0 < a - c := by rw [hc]; nlinarith
  have hGne : a - c ≠ 0 := ne_of_gt hG
  have hgap : gap x = a - c := by unfold gap; rw [hsin, mul_one]
  have hgrade : grade x = 0 := hcos
  have hvx : vx x = 0 := by unfold vx; rw [hgrade]; simp
  have hvy : vy x = 1 := by unfold vy; rw [hsin, hgap, mul_one]; exact div_self hGne
  obtain ⟨-, -, hE, hN⟩ := h x hx0
  unfold normalReaction at hN
  unfold kineticFactor potential cx cy cx' cy' at hE
  unfold cy'' cy' at hN
  rw [hgrade, hvx, hvy, hgap] at hN
  rw [hvx, hvy, hgap] at hE
  simp only [mul_zero, zero_div, zero_mul, add_zero, sub_zero, mul_one] at hN hE
  set w : ℝ := u x / (a - c) ^ 2 with hw
  have hu : u x = w * (a - c) ^ 2 := by rw [hw]; field_simp
  have hK : (a - c) ^ 2 * ((1 + c / (a - c)) ^ 2 + 3 / 16 / (a - c) ^ 2) = 11 / 16 := by
    field_simp
    rw [hc]; nlinarith
  have hN' : 0 ≤ -c * w + g * Real.cos θ := by
    have : -c / (a - c) ^ 2 * u x = -c * w := by rw [hw]; ring
    linarith
  have hE' : w / 2 * (11 / 16) + g * ((a + c) * Real.cos θ - x * Real.sin θ) = E := by
    rw [← hK, ← hE, hu]; ring
  have hgs : 0 < g * Real.sin θ := mul_pos hg hs
  have hMx : (11 / 16) * g * Real.cos θ - E + g * (a + c) * Real.cos θ < x * (g * Real.sin θ) := by
    rw [hM, div_lt_iff₀ hgs] at hxM; exact hxM
  rw [hc] at hN'
  nlinarith

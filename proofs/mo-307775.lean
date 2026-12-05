import OMAStatements.S_mo_307775
import Mathlib

/-!
Traverse a circle of radius 1/2 centred at (1/2, 1/2) N times per unit of time:
x t = 1/2 + cos (c t) / 2, y t = 1/2 + sin (c t) / 2 with c = 2 pi N.
The speed is c/2 = pi N > M and the curvature is that of a circle of radius 1/2, namely 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_307775.main := by
  intro M
  obtain ⟨N, hNM, hN1⟩ : ∃ N : ℕ, M < Real.pi * N ∧ (1 : ℝ) ≤ N := by
    refine ⟨⌈|M|⌉₊ + 1, ?_, ?_⟩
    · have h1 := Nat.le_ceil |M|
      have h2 := le_abs_self M
      have h3 := Real.pi_gt_three
      have h4 : (0 : ℝ) ≤ ⌈|M|⌉₊ := Nat.cast_nonneg _
      push_cast
      nlinarith
    · push_cast
      have h4 : (0 : ℝ) ≤ ⌈|M|⌉₊ := Nat.cast_nonneg _
      linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * Real.pi * N := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    have := Real.pi_pos
    positivity
  have hcM : M < c / 2 := by
    rw [hc]
    linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ → ℝ, x = fun t => 1 / 2 + Real.cos (c * t) / 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ → ℝ, y = fun t => 1 / 2 + Real.sin (c * t) / 2 := ⟨_, rfl⟩
  have hdx : deriv x = fun t => -(c / 2) * Real.sin (c * t) := by
    funext t
    have h := (((Real.hasDerivAt_cos (c * t)).comp t
      ((hasDerivAt_id' t).const_mul c)).div_const 2).const_add (1 / 2)
    have h' : HasDerivAt x (-(c / 2) * Real.sin (c * t)) t := by
      rw [hx]
      exact h.congr_deriv (by ring)
    exact h'.deriv
  have hdy : deriv y = fun t => (c / 2) * Real.cos (c * t) := by
    funext t
    have h := (((Real.hasDerivAt_sin (c * t)).comp t
      ((hasDerivAt_id' t).const_mul c)).div_const 2).const_add (1 / 2)
    have h' : HasDerivAt y ((c / 2) * Real.cos (c * t)) t := by
      rw [hy]
      exact h.congr_deriv (by ring)
    exact h'.deriv
  have hddx : deriv (deriv x) = fun t => -(c ^ 2 / 2) * Real.cos (c * t) := by
    funext t
    have h := ((Real.hasDerivAt_sin (c * t)).comp t
      ((hasDerivAt_id' t).const_mul c)).const_mul (-(c / 2))
    have h' : HasDerivAt (deriv x) (-(c ^ 2 / 2) * Real.cos (c * t)) t := by
      rw [hdx]
      exact h.congr_deriv (by ring)
    exact h'.deriv
  have hddy : deriv (deriv y) = fun t => -(c ^ 2 / 2) * Real.sin (c * t) := by
    funext t
    have h := ((Real.hasDerivAt_cos (c * t)).comp t
      ((hasDerivAt_id' t).const_mul c)).const_mul (c / 2)
    have h' : HasDerivAt (deriv y) (-(c ^ 2 / 2) * Real.sin (c * t)) t := by
      rw [hdy]
      exact h.congr_deriv (by ring)
    exact h'.deriv
  have hsq : ∀ t, deriv x t ^ 2 + deriv y t ^ 2 = (c / 2) ^ 2 := by
    intro t
    simp only [hdx, hdy]
    linear_combination (c / 2) ^ 2 * Real.sin_sq_add_cos_sq (c * t)
  have hs : ∀ t, OMA.S_mo_307775.speed x y t = c / 2 := by
    intro t
    rw [OMA.S_mo_307775.speed, hsq t]
    exact Real.sqrt_sq (by linarith)
  have key : ∀ t, deriv x t * deriv (deriv y) t - deriv y t * deriv (deriv x) t = c ^ 3 / 4 := by
    intro t
    rw [hddx, hddy]
    simp only [hdx, hdy]
    linear_combination (c ^ 3 / 4) * Real.sin_sq_add_cos_sq (c * t)
  have hper : ∀ t : ℝ, c * (t + 1) = c * t + N * (2 * Real.pi) := by
    intro t
    rw [hc]
    ring
  refine ⟨x, y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [hx]
    exact contDiff_const.add ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const 2)
  · intro k
    rw [hy]
    exact contDiff_const.add ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 2)
  · intro t
    simp only [hx]
    rw [hper t, Real.cos_add_nat_mul_two_pi]
  · intro t
    simp only [hy]
    rw [hper t, Real.sin_add_nat_mul_two_pi]
  · intro t _
    refine ⟨?_, ?_, ?_⟩
    · simp only [hx, Set.mem_Icc]
      constructor <;> linarith [Real.neg_one_le_cos (c * t), Real.cos_le_one (c * t)]
    · simp only [hy, Set.mem_Icc]
      constructor <;> linarith [Real.neg_one_le_sin (c * t), Real.sin_le_one (c * t)]
    · rw [hs t]
      exact hcM
  · intro t
    rw [OMA.S_mo_307775.curvature, key, hs, abs_of_pos (div_pos (pow_pos hcpos 3) (by norm_num)),
      div_eq_iff (pow_ne_zero 3 (div_pos hcpos two_pos).ne')]
    ring

import OMAStatements.S_mo_430216

-- Problem: Estimate the second derivative of a Jacobi field
-- Upstream: formal-conjectures statements/mo-430216.lean:0 (declaration OMA.S_mo_430216.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Write `T x = R x U U` and `Q x = ⟪T x, x⟫`. The symmetries of `R` make `T` symmetric,
`⟪T x, y⟫ = ⟪T y, x⟫`, and the sectional bounds give `0 ≤ Q x ≤ c ‖x‖²` with `c = k ‖U‖²`.
Polarization: `4 ⟪T x, y⟫ = Q (x + y) - Q (x - y) ≤ c ‖x + y‖²`. With `x = b • V`,
`y = a • T V` (`a = ‖V‖`, `b = ‖T V‖`) this reads `4 a b³ ≤ 4 c a² b²`, so `b ≤ c a`.
Hence `‖R V U U‖ ≤ k ‖U‖² ‖V‖ ≤ k r²`.
-/

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_430216.main := by
  intro E _ _ _ R k r hsym hk hsec U V Vpp hU hV hVpp
  refine ⟨by rw [hVpp, norm_neg], ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := hsym
  set T : E → E := fun x => R x U U with hT
  have Tadd : ∀ x y, T (x + y) = T x + T y := fun x y => by simp [hT]
  have Tsub : ∀ x y, T (x - y) = T x - T y := fun x y => by simp [hT]
  have Tsmul : ∀ (s : ℝ) x, T (s • x) = s • T x := fun s x => by simp [hT]
  -- symmetry
  have Tsymm : ∀ x y, ⟪T x, y⟫_ℝ = ⟪T y, x⟫_ℝ := by
    intro x y
    simp only [hT]
    rw [h3 x U U y, h1 U y x, inner_neg_left, h2 y U x U]
    ring
  set c : ℝ := k * ‖U‖ ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have Qnn : ∀ x, 0 ≤ ⟪T x, x⟫_ℝ := fun x => (hsec x U).1
  have Qle : ∀ x, ⟪T x, x⟫_ℝ ≤ c * ‖x‖ ^ 2 := by
    intro x
    have := (hsec x U).2
    have : k * (‖x‖ ^ 2 * ‖U‖ ^ 2 - ⟪x, U⟫_ℝ ^ 2) ≤ k * (‖x‖ ^ 2 * ‖U‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ⟪x, U⟫_ℝ]) hk
    simp only [hT] at *
    nlinarith
  have polar : ∀ x y, 4 * ⟪T x, y⟫_ℝ ≤ c * ‖x + y‖ ^ 2 := by
    intro x y
    have e : ⟪T (x + y), x + y⟫_ℝ - ⟪T (x - y), x - y⟫_ℝ = 4 * ⟪T x, y⟫_ℝ := by
      rw [Tadd, Tsub, inner_add_left, inner_add_right, inner_add_right, inner_sub_left,
        inner_sub_right, inner_sub_right, Tsymm y x]
      ring
    linarith [Qle (x + y), Qnn (x - y)]
  -- the operator bound
  have key : ‖T V‖ ≤ c * ‖V‖ := by
    rcases (norm_nonneg (T V)).eq_or_lt with hb0 | hb0
    · rw [← hb0]; positivity
    rcases (norm_nonneg V).eq_or_lt with ha0 | ha0
    · have hV0 : V = 0 := norm_eq_zero.1 ha0.symm
      have : T V = 0 := by simp [hT, hV0]
      rw [this, norm_zero]; positivity
    have hp := polar (‖T V‖ • V) (‖V‖ • T V)
    rw [Tsmul, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq] at hp
    have hn : ‖‖T V‖ • V + ‖V‖ • T V‖ ≤ 2 * ‖V‖ * ‖T V‖ := by
      calc ‖‖T V‖ • V + ‖V‖ • T V‖ ≤ ‖‖T V‖ • V‖ + ‖‖V‖ • T V‖ := norm_add_le _ _
        _ = 2 * ‖V‖ * ‖T V‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0.le, Real.norm_of_nonneg ha0.le]; ring
    have hn2 : ‖‖T V‖ • V + ‖V‖ • T V‖ ^ 2 ≤ (2 * ‖V‖ * ‖T V‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    simp only [RCLike.conj_to_real] at hp
    have hab : 0 < ‖V‖ * ‖T V‖ := mul_pos ha0 hb0
    have : 4 * (‖V‖ * ‖T V‖) * ‖T V‖ ^ 2 ≤ 4 * (‖V‖ * ‖T V‖) * (c * ‖V‖ * ‖T V‖) := by
      nlinarith [mul_le_mul_of_nonneg_left hn2 hc0]
    have h4 : 0 < 4 * (‖V‖ * ‖T V‖) := by positivity
    have h5 := le_of_mul_le_mul_left this h4
    have h6 : ‖T V‖ * ‖T V‖ ≤ (c * ‖V‖) * ‖T V‖ := by nlinarith
    exact le_of_mul_le_mul_right h6 hb0
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg U) hU
  calc ‖R V U U‖ = ‖T V‖ := rfl
    _ ≤ c * ‖V‖ := key
    _ ≤ k * r ^ 2 := by
      rw [hc]
      have hU2 : ‖U‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg U) hU.le 2
      have : k * ‖U‖ ^ 2 ≤ k * r ^ 2 := mul_le_mul_of_nonneg_left hU2 hk
      have : 0 ≤ k * ‖U‖ ^ 2 := by positivity
      nlinarith [norm_nonneg V]

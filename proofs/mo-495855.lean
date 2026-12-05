import OMAStatements.S_mo_495855

theorem OMA.solution : type_of% @OMA.S_mo_495855.main := by
  intro n F G x₀ hG hGx₀
  constructor
  · rintro ⟨x, hx0, hxd⟩ ⟨C, hC0, hbound⟩
    refine ⟨x, ⟨hx0, hxd⟩, ?_⟩
    let u : ℝ → ℝ := fun t => G (x t)
    have hu0 : u 0 = 0 := by simp [u, hx0, hGx₀]
    have hud : ∀ t : ℝ, HasDerivAt u (fderiv ℝ G (x t) (F (x t))) t := fun t =>
      (hG (x t)).hasFDerivAt.comp_hasDerivAt t (hxd t)
    have hu_sq_d : ∀ t : ℝ, HasDerivAt (fun s => u s ^ 2) (2 * u t * fderiv ℝ G (x t) (F (x t))) t := by
      intro t
      have h := (hud t).pow 2
      have heq : (2 : ℕ) * u t ^ (2 - 1) * fderiv ℝ G (x t) (F (x t)) = 2 * u t * fderiv ℝ G (x t) (F (x t)) := by
        simp [pow_one]
      rwa [heq] at h
    intro t
    have hzero : u t ^ 2 = 0 := by
      by_cases ht : 0 ≤ t
      · let φ : ℝ → ℝ := fun s => Real.exp (-(2 * C) * s) * u s ^ 2
        have hφ_deriv : ∀ s : ℝ, HasDerivAt φ
            (Real.exp (-(2 * C) * s) * (2 * u s * fderiv ℝ G (x s) (F (x s)) - 2 * C * u s ^ 2)) s := by
          intro s
          have hexp : HasDerivAt (fun r => Real.exp (-(2 * C) * r))
              (Real.exp (-(2 * C) * s) * (-(2 * C))) s := by
            have := ((hasDerivAt_id s).const_mul (-(2 * C))).exp
            simpa [mul_comm] using this
          have hmul := hexp.mul (hu_sq_d s)
          have heq : Real.exp (-(2 * C) * s) * -(2 * C) * u s ^ 2 +
              Real.exp (-(2 * C) * s) * (2 * u s * fderiv ℝ G (x s) (F (x s))) =
              Real.exp (-(2 * C) * s) * (2 * u s * fderiv ℝ G (x s) (F (x s)) - 2 * C * u s ^ 2) := by ring
          rwa [heq] at hmul
        have hφ_nonpos : ∀ s : ℝ, deriv φ s ≤ 0 := by
          intro s
          rw [(hφ_deriv s).deriv]
          have hb := hbound (x s)
          rw [Real.norm_eq_abs, Real.norm_eq_abs] at hb
          have h1 : u s * fderiv ℝ G (x s) (F (x s)) ≤ |u s| * |fderiv ℝ G (x s) (F (x s))| := by
            rw [← abs_mul]; exact le_abs_self _
          have h2 : |u s| * |fderiv ℝ G (x s) (F (x s))| ≤ |u s| * (C * |u s|) :=
            mul_le_mul_of_nonneg_left hb (abs_nonneg _)
          have h3 : |u s| * (C * |u s|) = C * u s ^ 2 := by
            rw [mul_left_comm, ← sq, sq_abs]
          have h4 : 2 * u s * fderiv ℝ G (x s) (F (x s)) - 2 * C * u s ^ 2 ≤ 0 := by linarith
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h4
        have hanti : Antitone φ := antitone_of_deriv_nonpos (fun s => (hφ_deriv s).differentiableAt) hφ_nonpos
        have hle : φ t ≤ φ 0 := hanti ht
        have hφ0 : φ 0 = 0 := by simp [φ, hu0]
        rw [hφ0] at hle
        have hnn : 0 ≤ φ t := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
        have hφt0 : φ t = 0 := le_antisymm hle hnn
        exact (mul_eq_zero.mp hφt0).resolve_left (Real.exp_pos _).ne'
      · push_neg at ht
        let φ : ℝ → ℝ := fun s => Real.exp (2 * C * s) * u s ^ 2
        have hφ_deriv : ∀ s : ℝ, HasDerivAt φ
            (Real.exp (2 * C * s) * (2 * u s * fderiv ℝ G (x s) (F (x s)) + 2 * C * u s ^ 2)) s := by
          intro s
          have hexp : HasDerivAt (fun r => Real.exp (2 * C * r))
              (Real.exp (2 * C * s) * (2 * C)) s := by
            have := ((hasDerivAt_id s).const_mul (2 * C)).exp
            simpa [mul_comm] using this
          have hmul := hexp.mul (hu_sq_d s)
          have heq : Real.exp (2 * C * s) * (2 * C) * u s ^ 2 +
              Real.exp (2 * C * s) * (2 * u s * fderiv ℝ G (x s) (F (x s))) =
              Real.exp (2 * C * s) * (2 * u s * fderiv ℝ G (x s) (F (x s)) + 2 * C * u s ^ 2) := by ring
          rwa [heq] at hmul
        have hφ_nonneg : ∀ s : ℝ, 0 ≤ deriv φ s := by
          intro s
          rw [(hφ_deriv s).deriv]
          have hb := hbound (x s)
          rw [Real.norm_eq_abs, Real.norm_eq_abs] at hb
          have h1 : -(u s * fderiv ℝ G (x s) (F (x s))) ≤ |u s| * |fderiv ℝ G (x s) (F (x s))| := by
            rw [← abs_mul]; exact neg_le_abs _
          have h2 : |u s| * |fderiv ℝ G (x s) (F (x s))| ≤ |u s| * (C * |u s|) :=
            mul_le_mul_of_nonneg_left hb (abs_nonneg _)
          have h3 : |u s| * (C * |u s|) = C * u s ^ 2 := by
            rw [mul_left_comm, ← sq, sq_abs]
          have h4 : 0 ≤ 2 * u s * fderiv ℝ G (x s) (F (x s)) + 2 * C * u s ^ 2 := by linarith
          exact mul_nonneg (Real.exp_pos _).le h4
        have hmono : Monotone φ := monotone_of_deriv_nonneg (fun s => (hφ_deriv s).differentiableAt) hφ_nonneg
        have hle : φ t ≤ φ 0 := hmono ht.le
        have hφ0 : φ 0 = 0 := by simp [φ, hu0]
        rw [hφ0] at hle
        have hnn : 0 ≤ φ t := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
        have hφt0 : φ t = 0 := le_antisymm hle hnn
        exact (mul_eq_zero.mp hφt0).resolve_left (Real.exp_pos _).ne'
    exact sq_eq_zero_iff.mp hzero
  · intro hne
    rintro ⟨x, ⟨hx0, hxd⟩, hGx⟩
    have h1 : HasDerivAt (fun t => G (x t)) (fderiv ℝ G x₀ (F x₀)) 0 := by
      have h := (hG (x 0)).hasFDerivAt.comp_hasDerivAt 0 (hxd 0)
      rw [hx0] at h
      exact h
    have h2 : HasDerivAt (fun t => G (x t)) 0 0 := by
      have heq : (fun t => G (x t)) = fun _ => (0 : ℝ) := funext hGx
      rw [heq]
      exact hasDerivAt_const 0 (0 : ℝ)
    exact hne (h1.unique h2)

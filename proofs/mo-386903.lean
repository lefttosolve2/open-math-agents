import OMAStatements.S_mo_386903

open OMA.S_mo_386903

private theorem expTransfer (f f' : ℝ → ℝ) (h : ∀ t, HasDerivAt f (f' t) t) :
    (∃ x : ℝ, MultipleZero (fun t => f (Real.exp t)) x) ↔
      ∃ y : ℝ, 0 < y ∧ f y = 0 ∧ f' y = 0 := by
  have hd (x : ℝ) : deriv (fun t => f (Real.exp t)) x = f' (Real.exp x) * Real.exp x :=
    ((h (Real.exp x)).comp x (Real.hasDerivAt_exp x)).deriv
  constructor
  · rintro ⟨x, hx, hdx⟩
    refine ⟨Real.exp x, Real.exp_pos x, hx, ?_⟩
    rw [hd] at hdx
    exact (mul_eq_zero.mp hdx).resolve_right (Real.exp_pos x).ne'
  · rintro ⟨y, hy, h0, h1⟩
    refine ⟨Real.log y, ?_⟩
    constructor
    · simpa only [Real.exp_log hy] using h0
    · rw [hd, Real.exp_log hy, h1, zero_mul]

private theorem logTransfer (f f' : ℝ → ℝ) (h : ∀ t, HasDerivAt f (f' t) t) :
    (∃ x : ℝ, 0 < x ∧ MultipleZero (fun t => f (Real.log t)) x) ↔
      ∃ y : ℝ, f y = 0 ∧ f' y = 0 := by
  have hd (x : ℝ) (hx : 0 < x) :
      deriv (fun t => f (Real.log t)) x = f' (Real.log x) * x⁻¹ :=
    ((h (Real.log x)).comp x (Real.hasDerivAt_log hx.ne')).deriv
  constructor
  · rintro ⟨x, hx, h0, h1⟩
    refine ⟨Real.log x, h0, ?_⟩
    rw [hd x hx] at h1
    exact (mul_eq_zero.mp h1).resolve_right (inv_ne_zero hx.ne')
  · rintro ⟨y, h0, h1⟩
    refine ⟨Real.exp y, Real.exp_pos y, ?_⟩
    constructor
    · simpa only [Real.log_exp] using h0
    · rw [hd _ (Real.exp_pos y), Real.log_exp, h1, zero_mul]

theorem OMA.solution : type_of% @OMA.S_mo_386903.main := by
  constructor
  · intro p
    exact ⟨expTransfer _ _ p.hasDerivAt, logTransfer _ _ p.hasDerivAt⟩
  · intro a b c ha
    let f (x : ℝ) := a * x ^ 2 + b * x + c
    let f' (x : ℝ) := 2 * a * x + b
    have hderiv (x : ℝ) : HasDerivAt f (f' x) x := by
      have H := (((hasDerivAt_id x).pow 2).const_mul a |>.add
        ((hasDerivAt_id x).const_mul b)).add_const c
      change HasDerivAt f _ x at H
      convert H using 1
      simp [f', pow_one, mul_comm, mul_left_comm]
    change ((∃ x, MultipleZero (fun t => f (Real.exp t)) x) ↔ _) ∧
      ((∃ x, 0 < x ∧ MultipleZero (fun t => f (Real.log t)) x) ↔ _)
    rw [expTransfer _ _ hderiv, logTransfer _ _ hderiv]
    let r := -b / (2 * a)
    have heq (x : ℝ) : f' x = 0 ↔ x = r := by
      dsimp [f', r]
      rw [eq_div_iff (mul_ne_zero two_ne_zero ha)]
      constructor <;> intro h <;> linarith only [h]
    have hz : f r = 0 ↔ discrim a b c = 0 := by
      dsimp [f, r, discrim]
      constructor
      · intro h
        field_simp at h
        linear_combination -h
      · intro h
        field_simp
        linear_combination -h
    simp only [heq]
    constructor
    · constructor
      · rintro ⟨x, hx, h0, rfl⟩
        exact ⟨hz.mp h0, hx⟩
      · rintro ⟨h0, hr⟩
        exact ⟨r, hr, hz.mpr h0, rfl⟩
    · simp [and_comm, hz]

import OMAStatements.S_mo_32775

open OMA.S_mo_32775 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_32775.main := by
  classical
  intro s
  let T (q : ℂ) : Module.End ℂ (Polynomial ℂ) :=
    { toFun := fun f => X * f + C s * f.comp (C q * X)
      map_add' := by intro a b; simp only [add_comp, mul_add]; abel
      map_smul' := by
        intro a f
        change X * (a • f) + C s * (a • f).comp (C q * X) = a • (X * f + C s * f.comp (C q * X))
        simp only [Polynomial.smul_eq_C_mul, mul_comp, C_comp]
        ring }
  let B := fun q => T q - algebraMap ℂ (Module.End ℂ (Polynomial ℂ)) s
  refine ⟨fun n => (X + C s) ^ n, B, fun _ => rfl, ?_, ?_⟩
  · intro f
    change X * f + C s * f.comp (C 1 * X) - s • f = X * f
    simp only [map_one, one_mul, comp_X, Polynomial.smul_eq_C_mul, add_sub_cancel_right]
  · intro q n
    have vanish : ∀ a b : ℕ, a < b → gaussian q a b = 0 := by
      intro a
      induction a with
      | zero => intro b h; cases b <;> simp_all [gaussian]
      | succ a ih =>
        intro b h
        cases b with
        | zero => omega
        | succ b => rw [gaussian, ih b (by omega), ih (b+1) (by omega)]; ring
    have ev : aeval (B q) (X + C s) = T q := by simp [B]
    simp only [map_pow, ev]
    induction n with
    | zero =>
      intro j
      cases j <;> simp [gaussian, Polynomial.coeff_one]
    | succ n ih =>
      intro j
      rw [pow_succ', Module.End.mul_apply]
      change (X * _ + C s * ( ((T q)^n) (1 : Polynomial ℂ)).comp (C q * X)).coeff j = _
      cases j with
      | zero =>
        simp only [coeff_add, coeff_X_mul_zero, zero_add, coeff_C_mul, comp_C_mul_X_coeff,
          ih, gaussian, pow_zero, mul_one, one_mul, Nat.sub_zero]
        rw [pow_succ]
        ring
      | succ j =>
        simp only [coeff_add, coeff_X_mul, coeff_C_mul, comp_C_mul_X_coeff, ih, gaussian,
          Nat.succ_sub_succ_eq_sub]
        by_cases h : j < n
        · have e : n - j = (n - (j + 1)) + 1 := by omega
          rw [e, pow_succ]
          ring
        · rw [vanish n (j + 1) (by omega)]
          ring

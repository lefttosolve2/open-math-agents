import OMAStatements.S_mo_455740

open OMA.S_mo_455740

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455740.main) := by
  intro h
  let A : ℝ → ℝ := fun x => Real.exp (Real.sin x)
  let B : ℝ → ℝ := fun x => Real.exp (-Real.sin x)
  let C : ℝ → ℝ := fun _ => 1
  have hA : Weight A := by
    refine ⟨Real.contDiff_sin.exp, ?_, fun x => Real.exp_pos (Real.sin x)⟩
    intro x
    change Real.exp (Real.sin (x + 2 * Real.pi)) = Real.exp (Real.sin x)
    rw [Real.sin_add_two_pi]
  have hB : Weight B := by
    refine ⟨Real.contDiff_sin.neg.exp, ?_, fun x => Real.exp_pos (-Real.sin x)⟩
    intro x
    change Real.exp (-Real.sin (x + 2 * Real.pi)) = Real.exp (-Real.sin x)
    rw [Real.sin_add_two_pi]
  have hC : Weight C := by
    exact ⟨contDiff_const, fun _ => rfl, fun _ => zero_lt_one⟩
  have hABC : ∀ x, A x * B x * C x = 1 := by
    intro x
    change Real.exp (Real.sin x) * Real.exp (-Real.sin x) * 1 = 1
    rw [mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  let s : ℝ → ℝ := scalar A B C 1 0 0
  have hs : s = fun x => B x * (3 : ℝ)⁻¹ := by
    funext x
    simp only [s, scalar, A, B, Real.exp_neg, div_eq_mul_inv, zero_mul, add_zero, one_mul]
  have dA : HasDerivAt A 1 0 := by
    simpa [A] using (Real.hasDerivAt_sin 0).exp
  have dB : HasDerivAt B (-1) 0 := by
    simpa [B] using (Real.hasDerivAt_sin 0).neg.exp
  have dC : HasDerivAt C 0 0 := hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have ds : HasDerivAt s (-(1 / 3)) 0 := by
    rw [hs]
    simpa only [one_div, neg_mul, one_mul] using dB.mul_const ((3 : ℝ)⁻¹)
  have A0 : A 0 = 1 := by simp [A]
  have B0 : B 0 = 1 := by simp [B]
  have C0 : C 0 = 1 := rfl
  have s0 : s 0 = 1 / 3 := by simp only [hs, B0, one_mul, one_div]
  have he := h A B C hA hB hC hABC 1 0 0 0
  change deriv (s * A) 0 * B 0 * C 0 +
    deriv (s * B) 0 * A 0 * C 0 +
    deriv (s * C) 0 * A 0 * B 0 = 0 at he
  rw [(ds.mul dA).deriv, (ds.mul dB).deriv, (ds.mul dC).deriv,
    A0, B0, C0, s0] at he
  norm_num at he

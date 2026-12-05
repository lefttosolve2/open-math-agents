import OMAStatements.S_mo_366570

open OMA.S_mo_366570

theorem OMA.solution : type_of% @OMA.S_mo_366570.main := by
  intro n b c x y z
  have h (p q r : V n) : HasDerivAt (fun t : ℝ => deform b c t p (deform b c t q r))
      (b p (c q r) + c p (b q r)) 0 := by
    have h₁ := (hasDerivAt_id (0 : ℝ)).smul_const (b p (c q r))
    have h₂ := (hasDerivAt_id (0 : ℝ)).smul_const (c p (b q r))
    have h₃ := (hasDerivAt_pow 2 (0 : ℝ)).smul_const (c p (c q r))
    have hD := (((hasDerivAt_const (0 : ℝ) (b p (b q r))).add h₁).add h₂).add h₃
    have he : (fun t : ℝ => deform b c t p (deform b c t q r)) =
        (((fun _ : ℝ => b p (b q r)) + (fun t : ℝ => id t • b p (c q r))) +
          (fun t : ℝ => id t • c p (b q r))) + (fun t : ℝ => t ^ 2 • c p (c q r)) := by
      funext t
      simp only [deform, Pi.add_apply, map_add, map_smul, smul_add, smul_smul, pow_two, id_eq]
      abel
    rw [he]
    simpa only [zero_add, one_smul, Nat.reduceSub, pow_one, mul_zero, zero_smul, add_zero] using hD
  exact (h x y z).add (h y z x) |>.add (h z x y) |>.congr_deriv (by abel)

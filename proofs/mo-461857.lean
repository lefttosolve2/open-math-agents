import OMAStatements.S_mo_461857

open Polynomial OMA.S_mo_461857

private noncomputable def H₂ : Polynomial ℝ := X ^ 2 - 1
private noncomputable def H₄ : Polynomial ℝ := X ^ 4 - 6 * X ^ 2 + 3

private noncomputable def evolve (t : ℝ) : Polynomial ℝ :=
  C (Real.exp (-16 * t)) * H₄ + C (6 * Real.exp (-4 * t)) * H₂ + 3

private theorem evolve_operator (a b c : ℝ) :
    operator (C a * H₄ + C b * H₂ + C c) = C (4 * a) * H₄ + C (2 * b) * H₂ := by
  norm_num [operator, H₂, H₄, derivative_mul, C_mul, C_ofNat]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_461857.main := by
  refine ⟨evolve, ?_, ?_, ?_, ?_⟩
  · intro t
    have h₂ : H₂.natDegree ≤ 2 := by unfold H₂; compute_degree
    have h₄ : H₄.natDegree ≤ 4 := by unfold H₄; compute_degree
    unfold evolve
    compute_degree
    exact max_le h₄ (h₂.trans (by decide))
  · intro x
    have h : (evolve 0).eval x = x ^ 4 := by
      simp [evolve, H₂, H₄]
      ring
    rw [h]
    positivity
  · intro t x
    have h (s : ℝ) : (evolve s).eval x =
        Real.exp (-16 * s) * H₄.eval x + 6 * Real.exp (-4 * s) * H₂.eval x + 3 := by
      simp [evolve]
    simp_rw [h]
    have h₁ := ((hasDerivAt_id t).const_mul (-16 : ℝ)).exp
    have h₂ := ((hasDerivAt_id t).const_mul (-4 : ℝ)).exp
    have hd : HasDerivAt (fun s => Real.exp (-16 * s) * H₄.eval x +
        6 * Real.exp (-4 * s) * H₂.eval x + 3)
        (Real.exp (-16 * t) * (-16) * H₄.eval x +
          6 * (Real.exp (-4 * t) * (-4)) * H₂.eval x) t := by
      simpa only [id_eq, Pi.add_apply, mul_one] using
        (((h₁.mul_const (H₄.eval x)).add ((h₂.const_mul 6).mul_const (H₂.eval x))).add_const 3)
    convert hd using 1
    change -(operator (operator (C (Real.exp (-16 * t)) * H₄ +
      C (6 * Real.exp (-4 * t)) * H₂ + C 3))).eval x = _
    rw [evolve_operator]
    rw [show C (4 * Real.exp (-16 * t)) * H₄ + C (2 * (6 * Real.exp (-4 * t))) * H₂ =
      C (4 * Real.exp (-16 * t)) * H₄ + C (2 * (6 * Real.exp (-4 * t))) * H₂ + C 0 by simp]
    rw [evolve_operator]
    simp
    ring
  · let t : ℝ := Real.log (4 / 3) / 4
    have ht : 0 < t := div_pos (Real.log_pos (by norm_num)) (by norm_num)
    have h₁ : Real.exp (-4 * t) = 3 / 4 := by
      dsimp [t]
      rw [show -4 * (Real.log (4 / 3) / 4) = -Real.log (4 / 3) by ring,
        Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    have h₂ : Real.exp (-16 * t) = (3 / 4) ^ 4 := by
      rw [← h₁, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    refine ⟨t, 0, ht, ?_⟩
    simp only [evolve, eval_add, eval_mul, eval_C, h₁, h₂]
    norm_num [H₂, H₄]

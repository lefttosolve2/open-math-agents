import OMAStatements.S_mo_328488

open OMA.S_mo_328488 Complex Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328488.main) := by
  intro alleged
  let w := phase 3
  let s : ℂ := Real.sqrt 3
  have hs2 : s ^ 2 = 3 := by
    dsimp [s]
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs : s ≠ 0 := by
    intro e
    simp [e] at hs2
  have hw : w = -(1 / 2) + s / 2 * I := by
    change exp (2 * (Real.pi : ℂ) / 3 * I) = _
    rw [show 2 * (Real.pi : ℂ) / 3 = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) by
      push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    ring
  have hw2 : w ^ 2 = -(1 / 2) - s / 2 * I := by
    rw [hw]
    linear_combination (s ^ 2 / 4) * I_sq - hs2 / 4
  have hw3 : w ^ 3 = 1 := by
    rw [pow_succ, hw2, hw]
    linear_combination (-s ^ 2 / 4) * I_sq + hs2 / 4
  have hw21 : w ^ 2 ≠ 1 := by
    rw [hw2]
    intro e
    have e' := congrArg re e
    have hsre : (s / 2 * I).re = 0 := by
      simp [s, mul_re]
    norm_num [hsre] at e'
  let c : Fin 3 → ℂ := ![1, w ^ 2, w ^ 2]
  let g := algebraMap ℂ (Square 3)
  let U : Fin 3 → Square 3 := fun k => g (c k)
  have hU (k : Fin 3) : U k ^ 3 = 1 := by
    change g (c k) ^ 3 = 1
    rw [← map_pow, ← map_one g]
    congr 1
    fin_cases k <;> simp [c, pow_right_comm w 2 3, hw3]
  have hphase : exp ((Real.pi : ℂ) / (2 : ℝ) * I) = I := by
    simp
  have hdft (l : Fin 3) : (I / s * ∑ k : Fin 3, w ^ (k.val * l.val) * c k) ^ 3 = 1 := by
    suffices he : I / s * ∑ k : Fin 3, w ^ (k.val * l.val) * c k =
        (if l = 0 then 1 else w) by
      rw [he]
      split <;> simp [hw3]
    fin_cases l
    all_goals
      simp [Fin.sum_univ_three, c, show w ^ 4 = w by rw [show 4 = 3 + 1 by decide, pow_succ, hw3, one_mul]]
    · rw [div_mul_eq_mul_div]
      apply (div_eq_iff hs).mpr
      rw [hw2]
      linear_combination -s * I_sq
    · rw [div_mul_eq_mul_div]
      apply (div_eq_iff hs).mpr
      rw [show w * w ^ 2 = 1 by nth_rw 1 [← pow_one w]; rw [← pow_add]; exact hw3,
        show w ^ 2 * w ^ 2 = w by rw [← pow_add, show 2 + 2 = 3 + 1 by decide, pow_succ, hw3, one_mul], hw]
      linear_combination s / 2 * I_sq - I / 2 * hs2
    · rw [div_mul_eq_mul_div]
      apply (div_eq_iff hs).mpr
      rw [show w * w ^ 2 = 1 by nth_rw 1 [← pow_one w]; rw [← pow_add]; exact hw3,
        show w ^ 2 * w ^ 2 = w by rw [← pow_add, show 2 + 2 = 3 + 1 by decide, pow_succ, hw3, one_mul], hw]
      linear_combination s / 2 * I_sq - I / 2 * hs2
  have hV (l : Fin 3) :
      ((exp ((Real.pi : ℂ) / (2 : ℝ) * I) / (Real.sqrt 3 : ℂ)) •
        (∑ k : Fin 3, phase 3 ^ (k.val * l.val) • U k)) ^ 3 = 1 := by
    rw [hphase]
    change ((I / s) • (∑ k : Fin 3, w ^ (k.val * l.val) • g (c k))) ^ 3 = 1
    have hsmul (a b : ℂ) : a • g b = g (a * b) := by
      rw [Algebra.smul_def, g.map_mul]
    simp_rw [hsmul]
    rw [← map_sum g, hsmul, ← g.map_pow, hdft, g.map_one]
  obtain ⟨P, hP, _, hclock, _⟩ := alleged 3 (by decide) 2 U (by norm_num) hU hV
  have hD : Matrix.diagonal (fun j : Fin 3 => w ^ j.val) = g (w ^ 2) := by
    have h := congrArg (fun M => Pᴴ * M * P) hclock
    change Pᴴ * g (w ^ 2) * P = Pᴴ * (P * Matrix.diagonal (fun j : Fin 3 => w ^ j.val) * Pᴴ) * P at h
    calc
      _ = (Pᴴ * P) * Matrix.diagonal (fun j : Fin 3 => w ^ j.val) * (Pᴴ * P) := by
        rw [hP, one_mul, mul_one]
      _ = Pᴴ * (P * Matrix.diagonal (fun j : Fin 3 => w ^ j.val) * Pᴴ) * P := by
        simp only [mul_assoc]
      _ = Pᴴ * g (w ^ 2) * P := h.symm
      _ = g (w ^ 2) := by rw [← Algebra.commutes (w ^ 2) Pᴴ, mul_assoc, hP, mul_one]
  have h0 := congrArg (fun M : Square 3 => M 0 0) hD
  change Matrix.diagonal (fun j : Fin 3 => w ^ j.val) 0 0 =
    Matrix.scalar (Fin 3) (w ^ 2) 0 0 at h0
  exact hw21 (by simpa using h0.symm)

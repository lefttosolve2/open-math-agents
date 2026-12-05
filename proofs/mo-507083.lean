import OMAStatements.S_mo_507083

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_507083.main := by
  dsimp only
  let L : Fin 4 → MvPolynomial (Fin 3) ℝ :=
    ![3 * X 0, 3 * X 1, 2 * (X 0 + X 1), 2 * (X 0 - X 1)]
  let F := (∏ j, (L j + X 2)) + ∏ j, (L j - X 2)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro a b
    change eval ![a, b, 0] F = 2 * ∏ j, eval ![a, b, 0] (L j)
    simp [F, two_mul]
  · intro z i
    change (eval z (L i + X 2) = 0 → _) ∧ (eval z (L i - X 2) = 0 → _)
    constructor
    · intro h
      have hz : (∏ j, eval z (L j + X 2)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h
      change eval z F = ∏ j, eval z (L j - X 2)
      rw [show F = (∏ j, (L j + X 2)) + ∏ j, (L j - X 2) from rfl,
        map_add, map_prod, hz, zero_add, map_prod]
    · intro h
      have hz : (∏ j, eval z (L j - X 2)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h
      change eval z F = ∏ j, eval z (L j + X 2)
      rw [show F = (∏ j, (L j + X 2)) + ∏ j, (L j - X 2) from rfl,
        map_add, map_prod (eval z) (fun j => L j - X 2), hz, add_zero, map_prod]
  · rintro ⟨c, a, b, d, h⟩
    change F = C c * ∏ i, (C (a i) * X 0 + C (b i) * X 1 + C (d i) * X 2) at h
    have hlead : eval (![0, 0, 1] : Fin 3 → ℝ) F = 2 := by
      have h₂ : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
      norm_num [F, L, Fin.prod_univ_succ, h₂]
    rw [h] at hlead
    have h₂ : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    simp only [map_mul, map_prod, map_add, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, h₂, mul_zero, zero_add, mul_one] at hlead
    have hd (i : Fin 4) : d i ≠ 0 := by
      intro hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero] at hlead
      norm_num at hlead
    let w : ℂ := (Real.sqrt 210 : ℂ) * Complex.I
    let ev := eval₂Hom (algebraMap ℝ ℂ) (![2, 5, w] : Fin 3 → ℂ)
    have hw : w ^ 2 = -210 := by
      rw [show w ^ 2 = ((Real.sqrt 210 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 by dsimp [w]; ring,
        Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 210)]
      norm_num
    have hroot : ev F = 0 := by
      have hform : ev F = 2 * (w ^ 2 - 36) * (w ^ 2 + 210) := by
        simp [ev, F, L, Fin.prod_univ_succ]
        ring
      rw [hform, hw]
      ring
    have hne (i : Fin 4) :
        ev (C (a i) * X 0 + C (b i) * X 1 + C (d i) * X 2) ≠ 0 := by
      intro hi
      have he := congrArg Complex.im hi
      simp [ev, w, Complex.mul_im] at he
      exact hd i he
    rw [h, map_mul, map_prod] at hroot
    have hc : c ≠ 0 := by
      intro hc
      simp [hc] at hlead
    have hev : ev (C c) ≠ 0 := by simpa [ev] using hc
    exact (mul_ne_zero hev (Finset.prod_ne_zero_iff.mpr (fun i _ => hne i))) hroot

import OMAStatements.S_mo_287724

open Polynomial OMA.S_mo_287724

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287724.main) := by
  intro h
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  have hsym : M.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hcp : M.charpoly = (X - 1) ^ (2 / 2) * (X + 1) ^ (2 / 2) := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
    simp [M]
  have hmul : M.charpoly = (X - 1) * (X + 1) := by simpa using hcp
  have heq := h 2 (by norm_num) (by decide) M hsym hcp (X + 1) hmul 2 (by norm_num)
  have hev := congrArg (eval 0) heq
  have hrhs : eval 0 ((X - C (2 : ℝ)) * (fun q => boxplus (2 - 1) q (X + 1))^[2 - 1] (X + 1)) = -4 := by
    change eval 0 ((X - C (2 : ℝ)) * boxplus 1 (X + 1) (X + 1)) = -4
    unfold boxplus
    simp [Finset.sum_range_succ, derivative_X, derivative_one, coeff_X, coeff_one]
    norm_num
  have hlhs : eval 0 (expectedCharpoly 2 M) = -2 := by
    have hcard : Fintype.card (Fin 2 → Equiv.Perm (Fin 2)) = 4 := by decide
    have hperm_eq : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
    have hpair : ∀ (a b : Equiv.Perm (Fin 2)),
        eval 0 (permConjugate a M + permConjugate b M).charpoly =
          if a = b then -4 else 0 := by
      intro a b
      have hp1 : permConjugate 1 M = M := rfl
      have h11 : permConjugate 1 M + permConjugate 1 M = !![(2 : ℝ), 0; 0, -2] := by
        rw [hp1]; ext i j; fin_cases i <;> fin_cases j
        · simp [M]; norm_num
        · simp [M]
        · simp [M]
        · simp [M]; norm_num
      have h1s : permConjugate 1 M + permConjugate (Equiv.swap 0 1) M = 0 := by
        rw [hp1]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [permConjugate, M, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hs1 : permConjugate (Equiv.swap 0 1) M + permConjugate 1 M = 0 := by
        rw [add_comm, h1s]
      have hss : permConjugate (Equiv.swap 0 1) M + permConjugate (Equiv.swap 0 1) M = !![(-2 : ℝ), 0; 0, 2] := by
        ext i j; fin_cases i <;> fin_cases j
        · simp [permConjugate, M, Equiv.symm_swap, Equiv.swap_apply_left]; norm_num
        · simp [permConjugate, M, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
        · simp [permConjugate, M, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
        · simp [permConjugate, M, Equiv.symm_swap, Equiv.swap_apply_right]; norm_num
      rcases hperm_eq a with rfl | rfl <;> rcases hperm_eq b with rfl | rfl
      · rw [if_pos rfl, h11, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
        simp [Matrix.scalar_apply]; norm_num
      · rw [if_neg (by decide), h1s, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
        simp [Matrix.scalar_apply]
      · rw [if_neg (by decide), hs1, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
        simp [Matrix.scalar_apply]
      · rw [if_pos rfl, hss, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
        simp [Matrix.scalar_apply]; norm_num
    have hsum : eval 0 (∑ σ : Fin 2 → Equiv.Perm (Fin 2),
        (∑ i, permConjugate (σ i) M).charpoly) = -8 := by
      rw [eval_finsetSum]
      simp_rw [Fin.sum_univ_two, hpair]
      have hfin : (∑ σ : Fin 2 → Equiv.Perm (Fin 2), if σ 0 = σ 1 then (-4 : ℝ) else 0) =
          (((Finset.univ.filter fun σ : Fin 2 → Equiv.Perm (Fin 2) => σ 0 = σ 1).card : ℕ) : ℝ) * (-4) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hfin, show (Finset.univ.filter fun σ : Fin 2 → Equiv.Perm (Fin 2) => σ 0 = σ 1).card = 2 by decide]
      norm_num
    rw [expectedCharpoly, hcard, eval_smul, smul_eq_mul, hsum]
    norm_num
  norm_cast at hev
  rw [hlhs, hrhs] at hev
  norm_num at hev

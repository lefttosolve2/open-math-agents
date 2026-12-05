import OMAStatements.S_mo_346962

open Matrix OMA.S_mo_346962


private lemma criterion (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    symmetrizable A ↔ realDiagonalizable A := by
  constructor
  · rintro ⟨P, S, hs, hA⟩
    have hh : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hs
    let U := Unitary.toUnits hh.eigenvectorUnitary
    have hUinv : U.inv = star (hh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
      change (↑(hh.eigenvectorUnitary⁻¹) : Matrix (Fin n) (Fin n) ℝ) =
        star (hh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
      rw [← Unitary.star_eq_inv, Unitary.coe_star]
    have hS : S = U.val * diagonal hh.eigenvalues * U.inv := by
      rw [hUinv]
      change S = (hh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        diagonal hh.eigenvalues * star (hh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
      simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp]
        using hh.spectral_theorem
    refine ⟨P * U, hh.eigenvalues, ?_⟩
    calc
      A = P.val * S * P.inv := hA
      _ = P.val * (U.val * diagonal hh.eigenvalues * U.inv) * P.inv :=
        congrArg (fun B => P.val * B * P.inv) hS
      _ = _ := by
        change P.val * (U.val * diagonal hh.eigenvalues * U.inv) * P.inv =
          P.val * U.val * diagonal hh.eigenvalues * (U.inv * P.inv)
        simp only [mul_assoc]
  · rintro ⟨P, d, hA⟩
    exact ⟨P, diagonal d, isSymm_diagonal _, hA⟩

private def A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 2, 1; 1, 0, 2; 2, 1, 0]

private lemma eval_A (x : ℝ) : A.charpoly.eval x = (x - 3) * (x ^ 2 + 3 * x + 3) := by
  rw [eval_charpoly, det_fin_three]
  simp [A, scalar_apply, Matrix.sub_apply]
  ring

private lemma no_real_diagonal : ¬ realDiagonalizable A := by
  rintro ⟨P, d, hA⟩
  have hp : A.charpoly = (diagonal d).charpoly := by
    rw [hA]
    rw [charpoly_mul_comm (P.val * diagonal d) P.inv, ← mul_assoc, P.inv_val, one_mul]
  have hd (i : Fin 3) : d i = 3 := by
    have hroot : A.charpoly.eval (d i) = 0 := by
      rw [hp, charpoly_diagonal, Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    rw [eval_A] at hroot
    have hpos : 0 < (d i) ^ 2 + 3 * d i + 3 := by
      nlinarith [sq_nonneg (d i + 3 / 2)]
    have hzero := (mul_eq_zero.mp hroot).resolve_right (ne_of_gt hpos)
    linarith
  have hdiag : diagonal d = (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [hd, h]
  have h3 : A = (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hA, hdiag, mul_smul_comm, smul_mul_assoc, mul_one, P.val_inv]
  have h := congrArg (fun B : Matrix (Fin 3) (Fin 3) ℝ => B 0 1) h3
  norm_num [A, Matrix.one_apply] at h

theorem OMA.solution : type_of% @OMA.S_mo_346962.main := by
  refine ⟨criterion, 3, A, ?_, ?_, ?_⟩
  · intro i j h
    unfold Nat.dist at h
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro i j hij _
    fin_cases i <;> fin_cases j <;> norm_num [A] at *
  · exact fun h => no_real_diagonal ((criterion _ _).mp h)

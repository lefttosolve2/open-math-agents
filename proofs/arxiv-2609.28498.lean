import OMAStatements.S_arxiv_2609_28498

namespace OMA.P_arxiv_2609_28498

open OMA.S_arxiv_2609_28498 Matrix

theorem solution : type_of% @OMA.S_arxiv_2609_28498.main := by
  intro x y r s ρ a t u hr hρ hx hy _ _ _ _
  let p₀ : Coord := ![r, s, ρ, a]
  let f : Coord → Coord := fun p => p 0 • x (p 1) - p 2 • y (p 3)
  let L : Coord →L[ℝ] Coord :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight (x s) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).smulRight (r • t) -
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).smulRight (y a) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).smulRight (ρ • u))
  have hf : HasFDerivAt f L p₀ := by
    have h0 : HasFDerivAt (fun p : Coord => p 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) p₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
    have h1 : HasFDerivAt (fun p : Coord => p 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) p₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
    have h2 : HasFDerivAt (fun p : Coord => p 2)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) p₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).hasFDerivAt
    have h3 : HasFDerivAt (fun p : Coord => p 3)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) p₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).hasFDerivAt
    have hx_comp : HasFDerivAt (fun p : Coord => x (p 1))
        ((ContinuousLinearMap.toSpanSingleton ℝ t).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)) p₀ := by
      have hx' : HasFDerivAt x (ContinuousLinearMap.toSpanSingleton ℝ t) (p₀ 1) := by
        simpa [p₀] using hx.hasFDerivAt
      exact hx'.comp p₀ h1
    have hy_comp : HasFDerivAt (fun p : Coord => y (p 3))
        ((ContinuousLinearMap.toSpanSingleton ℝ u).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)) p₀ := by
      have hy' : HasFDerivAt y (ContinuousLinearMap.toSpanSingleton ℝ u) (p₀ 3) := by
        simpa [p₀] using hy.hasFDerivAt
      exact hy'.comp p₀ h3
    have hleft : HasFDerivAt (fun p : Coord => p 0 • x (p 1))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight (x s) +
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).smulRight (r • t)) p₀ := by
      refine (h0.smul hx_comp).congr_fderiv ?_
      have hp0 : p₀ 0 = r := rfl
      have hp1 : p₀ 1 = s := rfl
      ext v i
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0, hp1]
      ring
    have hright : HasFDerivAt (fun p : Coord => p 2 • y (p 3))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).smulRight (y a) +
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).smulRight (ρ • u)) p₀ := by
      refine (h2.smul hy_comp).congr_fderiv ?_
      have hp2 : p₀ 2 = ρ := rfl
      have hp3 : p₀ 3 = a := rfl
      ext v i
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp2, hp3]
      ring
    exact hleft.sub hright
  dsimp only [jacobian]
  rw [hf.fderiv]
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    L.toLinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
  have hMT : M.transpose = Matrix.diagonal ![1, r, -1, -ρ] * Matrix.of ![x s, t, y a, u] := by
    ext i j
    simp only [M, transpose_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
      ContinuousLinearMap.coe_coe, diagonal_mul, of_apply]
    fin_cases i <;>
      simp [L, smul_eq_mul]
  rw [← Matrix.det_transpose, hMT, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four]
  have hprod : (![1, r, -1, -ρ] : Fin 4 → ℝ) 0 * ![1, r, -1, -ρ] 1 *
      ![1, r, -1, -ρ] 2 * ![1, r, -1, -ρ] 3 = r * ρ := by
    change (1 : ℝ) * r * (-1) * (-ρ) = r * ρ
    ring
  rw [hprod, abs_mul, abs_of_pos (mul_pos hr hρ)]

end OMA.P_arxiv_2609_28498

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_28498.main :=
  OMA.P_arxiv_2609_28498.solution

import OMAStatements.S_mo_311595

open Matrix
open OMA
open OMA.S_mo_311595 (A)

set_option maxHeartbeats 800000 in

theorem OMA.solution : type_of% @OMA.S_mo_311595.main := by
  set s : ℝ := Real.sqrt 3 with hsdef
  have hs : s ^ 2 = 3 := by rw [hsdef]; exact Real.sq_sqrt (by norm_num)
  have hs3 : (0:ℝ) < s := by rw [hsdef]; exact Real.sqrt_pos.2 (by norm_num)
  set y : ℝ := -((s - 2) / (2 * (s + 2))) with hydef
  have hkey : (s + 2) * y = -(s - 2) / 2 := by
    rw [hydef]; field_simp
  have hy : 0 ≤ y := by
    have h1 : (0:ℝ) ≤ 2 - s := by nlinarith [hs, hs3]
    rw [hydef, show -((s - 2) / (2 * (s + 2))) = (2 - s) / (2 * (s + 2)) from by ring]
    exact div_nonneg h1 (by positivity)
  have hy2 : (0:ℝ) ≤ 1 / 2 - y := by
    rw [hydef, show (1:ℝ)/2 - -((s - 2) / (2 * (s + 2))) = s / (s + 2) from by field_simp; ring]
    exact div_nonneg (by positivity) (by positivity)
  have hX' : S_mo_311595.X = !![(1:ℝ)/2, 0; 0, y] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S_mo_311595.X, ← hsdef, ← hydef, Matrix.of_apply] <;> ring
  have hXd : S_mo_311595.X = Matrix.diagonal ![1/2, y] := by
    rw [hX']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_apply, Matrix.of_apply] <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- trace A = -1
    show (!![(-1:ℝ), (s + 2)/2; (s - 2)/2, 0] : Matrix (Fin 2) (Fin 2) ℝ).trace = -1
    rw [Matrix.trace_fin_two_of]
    norm_num
  · -- charpoly
    have key : ∀ a b c d : ℝ, (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).charpoly
        = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C d)
          - Polynomial.C (b * c) := by
      intro a b c d
      have hcm : Matrix.charmatrix !![a, b; c, d]
          = !![Polynomial.X - Polynomial.C a, -Polynomial.C b;
               -Polynomial.C c, Polynomial.X - Polynomial.C d] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.charmatrix_apply, Matrix.diagonal_apply]
      rw [Matrix.charpoly, hcm, Matrix.det_fin_two_of]
      simp only [neg_mul_neg, ← map_mul]
    show (!![(-1:ℝ), (s + 2)/2; (s - 2)/2, 0] : Matrix (Fin 2) (Fin 2) ℝ).charpoly = _
    rw [key]
    have hbc : ((s + 2)/2) * ((s - 2)/2) = -(1/4 : ℝ) := by nlinarith [hs]
    rw [hbc]
    simp only [map_neg, map_one, map_zero]
    set u : Polynomial ℝ := Polynomial.C (1/2 : ℝ) with hu
    have hu1 : u + u = 1 := by rw [hu, ← map_add]; norm_num
    have hu2 : Polynomial.C (1/4 : ℝ) = u * u := by rw [hu, ← map_mul]; norm_num
    rw [hu2]
    linear_combination -hu1 * Polynomial.X
  · -- X.PosSemidef
    rw [hXd, posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp [hy]
  · -- -(A*X + X*Aᵀ) PSD
    have hoff : ((s + 2)/2) * y + (s - 2)/4 = 0 := by linear_combination hkey / 2
    have hoff2 : (s - 2)/4 + y * ((s + 2)/2) = 0 := by linear_combination hkey / 2
    have hsum : A * S_mo_311595.X + S_mo_311595.X * A.transpose
        = !![(-1:ℝ), ((s + 2)/2) * y + (s - 2)/4; (s - 2)/4 + y * ((s + 2)/2), 0] := by
      rw [hX']
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, A, ← hsdef,
          Matrix.of_apply, Fin.sum_univ_two, Fin.mk_zero, Fin.mk_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
        ring
    have hM : -(A * S_mo_311595.X + S_mo_311595.X * A.transpose) = !![1, 0; 0, 0] := by
      rw [hsum]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.neg_apply, Matrix.of_apply, Fin.mk_zero, Fin.mk_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hoff, hoff2] <;>
        ring
    have hMd : !![(1:ℝ), 0; 0, 0] = Matrix.diagonal ![1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, Matrix.of_apply] <;> ring
    rw [hM, hMd, posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp
  · -- (1/2)•1 - X PSD
    have hI : (1/2:ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - S_mo_311595.X
        = !![(0:ℝ), 0; 0, 1/2 - y] := by
      rw [hX']
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.smul_apply, Matrix.one_apply, Matrix.sub_apply, Matrix.of_apply] <;> ring
    have hId : !![(0:ℝ), 0; 0, 1/2 - y] = Matrix.diagonal ![0, 1/2 - y] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, Matrix.of_apply] <;> ring
    rw [hI, hId, posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp <;> linarith [hy2]
  · -- trace (A*X) = -1/2
    show (A * S_mo_311595.X).trace = -1/2
    rw [hX', Matrix.trace_fin_two]
    simp [Matrix.mul_apply, A, ← hsdef, Matrix.of_apply, Fin.sum_univ_two]
    ring

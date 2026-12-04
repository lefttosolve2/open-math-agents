import OMAStatements.S_arxiv_2611_09301

namespace OMA.X_arxiv_2611_09301

open Matrix OMA.S_arxiv_2611_09301

lemma shift_block (V : ℝ → ℂ) (N : ℕ) (α : ℝ) (E : ℂ) (k : ℕ) :
    (energyBlock V N α E (k + 1)).submatrix Fin.succ Fin.succ = energyBlock V N α E k := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, energyBlock, Fin.val_succ]
  have hd : i.val + 1 = j.val + 1 ↔ i.val = j.val := by omega
  have ho : i.val + 1 + 1 = j.val + 1 ∨ j.val + 1 + 1 = i.val + 1 ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by omega
  have ht : k + 1 - 1 - (i.val + 1) = k - 1 - i.val := by omega
  simp only [hd, ho, ht]

end OMA.X_arxiv_2611_09301

open Matrix OMA.S_arxiv_2611_09301 OMA.X_arxiv_2611_09301 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_09301.main := by
  intro V N α E _ _ _
  refine ⟨Matrix.det_fin_zero, fun _ => ?_, fun k _ => ?_⟩
  · rw [det_fin_one]
    simp [energyBlock]
  · let M := energyBlock V N α E (k + 2)
    let Q := M.submatrix Fin.succ (1 : Fin (k + 2)).succAbove
    have hM : M.submatrix Fin.succ Fin.succ = energyBlock V N α E (k + 1) :=
      shift_block V N α E (k + 1)
    have hQ : Q.submatrix Fin.succ Fin.succ = energyBlock V N α E k := by
      calc
        Q.submatrix Fin.succ Fin.succ = (M.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ := by
          apply Matrix.ext
          intro i j
          simp [Q, Matrix.submatrix_apply]
        _ = _ := by rw [hM, shift_block]
    have hM₀ : M 0 0 = E - V ((k + 1 : ℕ) / (N : ℝ)) := by
      simp [M, energyBlock]
    have hM₁ : M 0 1 = -(α : ℂ) := by
      simp [M, energyBlock]
    have hMfar (j : Fin k) : M 0 j.succ.succ = 0 := by
      simp [M, energyBlock]
    have hQ₀ : Q 0 0 = -(α : ℂ) := by
      simp [Q, M, Matrix.submatrix_apply, energyBlock]
    have hQfar (i : Fin k) : Q i.succ 0 = 0 := by
      simp [Q, M, Matrix.submatrix_apply, energyBlock]
    have hQdet : Q.det = -(α : ℂ) * (energyBlock V N α E k).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hQ₀, hQ, hQfar,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    change M.det = _
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, hM₀, Fin.succAbove_zero, hM,
      Fin.succ_zero_eq_one, Fin.val_one, pow_one, hM₁, hMfar, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    change _ + (-1 : ℂ) * (-(α : ℂ)) * Q.det = _
    rw [hQdet]
    ring

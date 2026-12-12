import OMAStatements.S_mo_22420

open OMA.S_mo_22420

private def Hval (n : ℕ) : ℕ → ℕ → Fin n → Fin n → ℤ
  | 0, k, i, j => base n k i j
  | p + 1, 0, i, j => Hval n p 1 i j
  | p + 1, k + 1, i, j => Hval n p k i j + Hval n p (k + 2) i j

private lemma H_succ_zero (n p : ℕ) :
    H n 0 (p + 1) 0 = (0 : ℤ) • H n 0 p 0 + H n 0 p 1 := rfl

private lemma H_succ_succ (n p k : ℕ) :
    H n 0 (p + 1) (k + 1) = H n 0 p k + (0 : ℤ) • H n 0 p (k + 1) + H n 0 p (k + 2) := rfl

private lemma H_apply (n p : ℕ) : ∀ (k : ℕ) (i j : Fin n), H n 0 p k i j = Hval n p k i j := by
  induction p with
  | zero => intro k i j; rfl
  | succ p ih =>
    intro k i j
    cases k with
    | zero =>
      rw [H_succ_zero]
      simp only [Hval, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, zero_add]
      exact ih 1 i j
    | succ k' =>
      rw [H_succ_succ]
      simp only [Hval, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero]
      rw [ih k' i j, ih (k' + 2) i j]

private lemma det_eq_4 (M N : Matrix (Fin 4) (Fin 4) ℤ)
    (h : (∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) * M 0 i * (M.submatrix Fin.succ i.succAbove).det) =
         (∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) * N 0 i * (N.submatrix Fin.succ i.succAbove).det)) :
    M.det = N.det := by
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero]
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_22420.main := by
  intro n hn p hp
  have hn' : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
    have : n ∈ ({1, 2, 3, 4} : Finset ℕ) := by
      rwa [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide] at hn
    simpa using this
  have hp' : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by
    have : p ∈ ({0, 1, 2, 3} : Finset ℕ) := by
      rwa [show Finset.range 4 = {0, 1, 2, 3} by decide] at hp
    simpa using this
  rcases hn' with rfl | rfl | rfl | rfl
  · rcases hp' with rfl | rfl | rfl | rfl <;>
    · simp only [Matrix.det_fin_one, Matrix.of_apply, H_apply]
      decide +kernel
  · rcases hp' with rfl | rfl | rfl | rfl <;>
    · simp only [Matrix.det_fin_two, Matrix.of_apply, H_apply]
      decide +kernel
  · rcases hp' with rfl | rfl | rfl | rfl <;>
    · simp only [Matrix.det_fin_three, Matrix.of_apply, H_apply]
      decide +kernel
  · rcases hp' with rfl | rfl | rfl | rfl <;>
    · apply det_eq_4
      simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
        Matrix.of_apply, H_apply]
      decide +kernel

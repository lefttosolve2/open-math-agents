import OMAStatements.S_arxiv_1906_02623
import Mathlib

lemma OMA.pascal1 (a b : ℕ) : (((a + 1 + (b + 1)).choose (a + 1) : ℕ) : ℤ) =
    ((a + b + 1).choose a : ℤ) + ((a + 1 + b).choose (a + 1) : ℤ) := by
  have e1 : a + 1 + (b + 1) = (a + b + 1) + 1 := by ring
  have e2 : a + 1 + b = a + b + 1 := by ring
  rw [e1, e2, Nat.choose_succ_succ]
  push_cast
  ring

open OMA.S_arxiv_1906_02623 in
lemma OMA.det_binom : ∀ n : ℕ, (binomMatrix n).det = 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, B = Matrix.of fun i j =>
        Fin.cases (1 : ℤ) (fun j' : Fin n => (((i : ℕ) + (j' : ℕ) + 1).choose (i : ℕ) : ℤ)) j :=
      ⟨_, rfl⟩
    have hB0 : ∀ i, B i 0 = 1 := by intro i; rw [hB]; rfl
    have hBs : ∀ i (j : Fin n), B i j.succ = (((i : ℕ) + (j : ℕ) + 1).choose (i : ℕ) : ℤ) := by
      intro i j; rw [hB]; rfl
    have hAB : (binomMatrix (n + 1)).det = B.det := by
      apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1)
      · intro i
        rw [hB0]
        simp [binomMatrix]
      · intro i j
        rw [hBs, one_mul]
        show ((((i : ℕ) + 1 + ((j.succ : Fin (n + 1)) : ℕ)).choose ((i : ℕ) + 1) : ℕ) : ℤ) =
          _ + ((((i : ℕ) + 1 + ((j.castSucc : Fin (n + 1)) : ℕ)).choose ((i : ℕ) + 1) : ℕ) : ℤ)
        rw [Fin.val_succ, Fin.val_castSucc]
        exact OMA.pascal1 _ _
    obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, D = Matrix.of fun i j =>
        Fin.cases (B 0 j) (fun i' : Fin n => B i'.succ j - B i'.castSucc j) i := ⟨_, rfl⟩
    have hDz : ∀ j, D 0 j = B 0 j := by intro j; rw [hD]; rfl
    have hDsucc : ∀ (i : Fin n) j, D i.succ j = B i.succ j - B i.castSucc j := by
      intro i j; rw [hD]; rfl
    have hBD : B.det = D.det := by
      apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
      · intro j; rw [hDz]
      · intro i j; rw [hDsucc]; ring
    have hD0 : ∀ i : Fin n, D i.succ 0 = 0 := by
      intro i; rw [hDsucc, hB0, hB0]; ring
    have hDs : ∀ (i j : Fin n), D i.succ j.succ = binomMatrix n i j := by
      intro i j
      rw [hDsucc, hBs, hBs, Fin.val_succ, Fin.val_castSucc]
      show _ = ((((i : ℕ) + 1 + (j : ℕ)).choose ((i : ℕ) + 1) : ℕ) : ℤ)
      have h := OMA.pascal1 (i : ℕ) (j : ℕ)
      have e : (i : ℕ) + 1 + (j : ℕ) + 1 = (i : ℕ) + 1 + ((j : ℕ) + 1) := by ring
      rw [e, h]; ring
    have hD00 : D 0 0 = 1 := by rw [hDz, hB0]
    have hsub : D.submatrix (Fin.succAbove 0) Fin.succ = binomMatrix n := by
      ext i j
      rw [Matrix.submatrix_apply, Fin.succAbove_zero]
      exact hDs i j
    rw [hAB, hBD, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [hD0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [hsub, ih, hD00]
    simp

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_02623.main := by
  intro n _
  exact OMA.det_binom n

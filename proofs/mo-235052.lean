import OMAStatements.S_mo_235052
import Mathlib

open OMA.S_mo_235052

theorem OMA.mo235052_set :
    (Finset.univ.filter (fun s : Fin 3 → Fin 3 × Fin 3 => IsChain s)) =
      {![(0, 1), (0, 2), (1, 2)], ![(0, 1), (1, 2), (0, 1)], ![(1, 2), (0, 1), (1, 2)],
        ![(1, 2), (0, 2), (0, 1)]} := by
  decide +kernel

theorem OMA.mo235052_key (A : Matrix (Fin 3) (Fin 3) ℤ) :
    alpha 3 A = (A 0 0 - A 0 1) * (A 1 0 - A 1 2) * (A 2 1 - A 2 2)
      + (A 0 0 - A 0 1) * (A 1 1 - A 1 2) * (A 2 0 - A 2 1)
      + (A 0 1 - A 0 2) * (A 1 0 - A 1 1) * (A 2 1 - A 2 2)
      + (A 0 1 - A 0 2) * (A 1 0 - A 1 2) * (A 2 0 - A 2 1) := by
  show (∑ s ∈ Finset.univ.filter (fun s : Fin 3 → Fin 3 × Fin 3 => IsChain s),
    ∏ k : Fin 3, (A k (s k).1 - A k (s k).2)) = _
  rw [OMA.mo235052_set]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [Fin.prod_univ_three]
  simp
  ring

theorem OMA.mo235052_rows (A : Matrix (Fin 3) (Fin 3) ℤ) (k l : Fin 3) :
    alpha 3 (A.submatrix (Equiv.swap k l) id) = alpha 3 A := by
  rw [OMA.mo235052_key, OMA.mo235052_key]
  fin_cases k <;> fin_cases l <;> simp [Matrix.submatrix, Equiv.swap_apply_def] <;> ring

theorem OMA.mo235052_cols (A : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 3) (hij : i ≠ j) :
    alpha 3 (A.submatrix id (Equiv.swap i j)) = - alpha 3 A := by
  rw [OMA.mo235052_key, OMA.mo235052_key]
  fin_cases i <;> fin_cases j <;> simp [Matrix.submatrix, Equiv.swap_apply_def] at hij ⊢ <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_235052.main := by
  intro A
  exact ⟨fun k l => OMA.mo235052_rows A k l, fun i j hij => OMA.mo235052_cols A i j hij⟩

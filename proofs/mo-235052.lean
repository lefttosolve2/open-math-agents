import OMAStatements.S_mo_235052
import Mathlib

-- For n = 3 the chains are exactly four sequences (checked by `decide`), so alpha is an explicit
-- cubic polynomial in the entries; the row and column swaps are then checked case by case.

namespace OMA.P235052

open OMA.S_mo_235052

def c1 : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]
def c2 : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (1, 2), (0, 1)]
def c3 : Fin 3 → Fin 3 × Fin 3 := ![(1, 2), (0, 1), (1, 2)]
def c4 : Fin 3 → Fin 3 × Fin 3 := ![(1, 2), (0, 2), (0, 1)]

theorem chains_iff : ∀ s : Fin 3 → Fin 3 × Fin 3,
    IsChain (n := 3) (m := 3) s ↔ s = c1 ∨ s = c2 ∨ s = c3 ∨ s = c4 := by
  decide +kernel

theorem filter_eq : (Finset.univ.filter (fun s : Fin 3 → Fin 3 × Fin 3 => IsChain (n := 3) (m := 3) s))
    = {c1, c2, c3, c4} := by
  ext s
  simp [chains_iff]

theorem alpha_eq (B : Matrix (Fin 3) (Fin 3) ℤ) : alpha 3 B =
    (B 0 0 - B 0 1) * (B 1 0 - B 1 2) * (B 2 1 - B 2 2) +
    (B 0 0 - B 0 1) * (B 1 1 - B 1 2) * (B 2 0 - B 2 1) +
    (B 0 1 - B 0 2) * (B 1 0 - B 1 1) * (B 2 1 - B 2 2) +
    (B 0 1 - B 0 2) * (B 1 0 - B 1 2) * (B 2 0 - B 2 1) := by
  show ∑ s ∈ Finset.univ.filter (fun s : Fin 3 → Fin 3 × Fin 3 => IsChain (n := 3) (m := 3) s),
    ∏ k : Fin 3, (B k (s k).1 - B k (s k).2) = _
  rw [filter_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Fin.prod_univ_three, c1, c2, c3, c4]
  ring

theorem main3 (A : Matrix (Fin 3) (Fin 3) ℤ) :
    (∀ k l : Fin 3, alpha 3 (A.submatrix (Equiv.swap k l) id) = alpha 3 A) ∧
    (∀ i j : Fin 3, i ≠ j → alpha 3 (A.submatrix id (Equiv.swap i j)) = - alpha 3 A) := by
  refine ⟨fun k l => ?_, fun i j hij => ?_⟩
  · rw [alpha_eq, alpha_eq]
    fin_cases k <;> fin_cases l <;> simp [Matrix.submatrix_apply, Equiv.swap_apply_def] <;> ring
  · rw [alpha_eq, alpha_eq]
    fin_cases i <;> fin_cases j <;> simp [Matrix.submatrix_apply, Equiv.swap_apply_def] at hij ⊢ <;>
      ring

end OMA.P235052

open OMA.P235052 in
theorem OMA.solution : type_of% @OMA.S_mo_235052.main := main3

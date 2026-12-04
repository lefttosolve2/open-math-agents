import OMAStatements.S_mse_2076778

/-! The five cells are distinct residues modulo the lattice spanned by (2,1) and (-1,2)
(index 5): the cell is determined by (2x + y) mod 5, and the lattice coordinates by division. -/

open OMA.S_mse_2076778

namespace T5

theorem c0 : cell 0 = (0, 0) := rfl
theorem c1 : cell 1 = (1, 0) := rfl
theorem c2 : cell 2 = (2, 0) := rfl
theorem c3 : cell 3 = (0, 1) := rfl
theorem c4 : cell 4 = (1, 1) := rfl

theorem ex (x y : ℤ) : ∃ (r : Fin 5) (i j : ℤ), place r i j = (x, y) := by
  rcases (by omega : (2 * x + y) % 5 = 0 ∨ (2 * x + y) % 5 = 1 ∨ (2 * x + y) % 5 = 2 ∨
      (2 * x + y) % 5 = 3 ∨ (2 * x + y) % 5 = 4) with h | h | h | h | h
  · refine ⟨0, (2 * x + y) / 5, (2 * y - x) / 5, ?_⟩
    simp only [place, c0, Prod.mk.injEq]
    constructor <;> omega
  · refine ⟨3, (2 * x + (y - 1)) / 5, (2 * (y - 1) - x) / 5, ?_⟩
    simp only [place, c3, Prod.mk.injEq]
    constructor <;> omega
  · refine ⟨1, (2 * (x - 1) + y) / 5, (2 * y - (x - 1)) / 5, ?_⟩
    simp only [place, c1, Prod.mk.injEq]
    constructor <;> omega
  · refine ⟨4, (2 * (x - 1) + (y - 1)) / 5, (2 * (y - 1) - (x - 1)) / 5, ?_⟩
    simp only [place, c4, Prod.mk.injEq]
    constructor <;> omega
  · refine ⟨2, (2 * (x - 2) + y) / 5, (2 * y - (x - 2)) / 5, ?_⟩
    simp only [place, c2, Prod.mk.injEq]
    constructor <;> omega

theorem uniq (r r' : Fin 5) (i j i' j' : ℤ) (h : place r i j = place r' i' j') :
    r = r' ∧ i = i' ∧ j = j' := by
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
    fin_cases r <;> simp
  have hr' : r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 ∨ r' = 4 := by
    fin_cases r' <;> simp
  simp only [place, Prod.mk.injEq] at h
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> rcases hr' with rfl | rfl | rfl | rfl | rfl <;>
    simp only [c0, c1, c2, c3, c4] at h <;>
    first
      | (refine ⟨rfl, ?_, ?_⟩ <;> omega)
      | (exfalso; omega)

end T5

theorem OMA.solution : type_of% @OMA.S_mse_2076778.main := by
  intro x y
  obtain ⟨r, i, j, h⟩ := T5.ex x y
  refine ⟨(r, i, j), h, ?_⟩
  rintro ⟨r', i', j'⟩ h'
  obtain ⟨a, b, c⟩ := T5.uniq r' r i' j' i j (h'.trans h.symm)
  rw [a, b, c]

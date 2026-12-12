-- Upstream: statements/mse-2076778.lean (declaration OMA.S_mse_2076778.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mse_2076778
import Mathlib

open OMA.S_mse_2076778

theorem OMA.solution : type_of% @OMA.S_mse_2076778.main := by
  intro x y
  have key : ∀ r : Fin 5, ∀ i j : ℤ, place r i j = (x, y) ↔
      ((cell r).1 + 2*i - j = x ∧ (cell r).2 + i + 2*j = y) := by
    intro r i j
    simp only [place, Prod.mk.injEq]
  have uniq : ∀ z z' : Fin 5 × ℤ × ℤ, place z.1 z.2.1 z.2.2 = (x, y) →
      place z'.1 z'.2.1 z'.2.2 = (x, y) → z' = z := by
    rintro ⟨r, i, j⟩ ⟨r', i', j'⟩ h h'
    have a := (key r i j).1 h
    have b := (key r' i' j').1 h'
    fin_cases r <;> fin_cases r' <;> simp [cell, Prod.ext_iff] at a b ⊢ <;> omega
  have hmod : (2*x+y) % 5 = 0 ∨ (2*x+y) % 5 = 1 ∨ (2*x+y) % 5 = 2 ∨ (2*x+y) % 5 = 3 ∨ (2*x+y) % 5 = 4 := by omega
  rcases hmod with h | h | h | h | h
  · have hz : place (0 : Fin 5) ((2*x+y)/5) ((2*y-x)/5) = (x, y) := by simp [place, cell]; omega
    exact ⟨((0 : Fin 5), (2*x+y)/5, (2*y-x)/5), hz, fun z' hz' => uniq _ z' hz hz'⟩
  · have hz : place (3 : Fin 5) ((2*x+y-1)/5) ((2*y-x-2)/5) = (x, y) := by simp [place, cell]; omega
    exact ⟨((3 : Fin 5), (2*x+y-1)/5, (2*y-x-2)/5), hz, fun z' hz' => uniq _ z' hz hz'⟩
  · have hz : place (1 : Fin 5) ((2*x+y-2)/5) ((2*y-x+1)/5) = (x, y) := by simp [place, cell]; omega
    exact ⟨((1 : Fin 5), (2*x+y-2)/5, (2*y-x+1)/5), hz, fun z' hz' => uniq _ z' hz hz'⟩
  · have hz : place (4 : Fin 5) ((2*x+y-3)/5) ((2*y-x+0)/5) = (x, y) := by simp [place, cell]; omega
    exact ⟨((4 : Fin 5), (2*x+y-3)/5, (2*y-x+0)/5), hz, fun z' hz' => uniq _ z' hz hz'⟩
  · have hz : place (2 : Fin 5) ((2*x+y-4)/5) ((2*y-x+2)/5) = (x, y) := by simp [place, cell]; omega
    exact ⟨((2 : Fin 5), (2*x+y-4)/5, (2*y-x+2)/5), hz, fun z' hz' => uniq _ z' hz hz'⟩

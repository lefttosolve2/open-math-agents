import OMAStatements.S_mo_470520
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Prod

-- Problem: increasing functions on lattices as CDFs (MathOverflow 470520)
-- Credit: @yhay81
-- Counterexample on Fin 2 × Fin 2 (Pinelis' grid with n = 1): f (x, y) = max x y.
-- Then μ (0,0) = 0, μ (1,0) = μ (0,1) = 1, so the total mass 1 forces μ (1,1) = -1.

namespace OMA.P470520

/-- `f (x, y) = max x y` on `Fin 2 × Fin 2`. -/
def g (p : Fin 2 × Fin 2) : ℝ := if p = (0, 0) then 0 else 1

theorem g_mono : Monotone g := by
  intro a b h
  unfold g
  have key : a = (0, 0) ∨ b ≠ (0, 0) ∨ (a = b) := by
    have k : ∀ a b : Fin 2 × Fin 2, a ≤ b → a = (0, 0) ∨ b ≠ (0, 0) ∨ (a = b) := by decide
    exact k a b h
  rcases key with h1 | h1 | h1
  · rw [if_pos h1]; split_ifs <;> norm_num
  · rw [if_neg h1]; split_ifs <;> norm_num
  · rw [h1]

end OMA.P470520

open OMA.P470520 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470520.main) := by
  intro h
  obtain ⟨μ, hpos, hsum, hcdf⟩ := h (Fin 2 × Fin 2) g g_mono
    (fun p => by unfold g; split_ifs <;> norm_num)
    (fun p => by unfold g; split_ifs <;> norm_num)
    (by unfold g; rw [if_neg (by decide)])
  have e00 := hcdf (0, 0)
  have e10 := hcdf (1, 0)
  have e01 := hcdf (0, 1)
  have f00 : Finset.univ.filter (fun q : Fin 2 × Fin 2 => q ≤ (0, 0)) = {(0, 0)} := by decide
  have f10 : Finset.univ.filter (fun q : Fin 2 × Fin 2 => q ≤ (1, 0)) = {(0, 0), (1, 0)} := by
    decide
  have f01 : Finset.univ.filter (fun q : Fin 2 × Fin 2 => q ≤ (0, 1)) = {(0, 0), (0, 1)} := by
    decide
  have fu : (Finset.univ : Finset (Fin 2 × Fin 2)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by
    decide
  rw [f00] at e00
  rw [f10] at e10
  rw [f01] at e01
  rw [fu] at hsum
  simp [g] at e00 e10 e01 hsum
  have := hpos (1, 1)
  linarith

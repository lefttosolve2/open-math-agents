import OMAStatements.S_mo_158509
import Mathlib

/-!
Disproof of the optimality claim of MathOverflow question 158509
(https://mathoverflow.net/questions/158509), as formalised in the statement: for the asker's
5 × 5 distance matrix, `S₂ = {{1,2,4},{3},{5}}` (i.e. `X = [1 1 2 1 3]`) is claimed to minimise
the total within-subset distance over all assignments into three nonempty subsets.

The assignment `X = [1 1 2 2 3]`, i.e. `{{1,2},{3,4},{5}}`, is feasible and has total distance
`R(1,2) + R(3,4) = 0.5657 + 0.7899 = 1.3556`, strictly less than
`R(1,2) + R(1,4) + R(2,4) = 0.5657 + 0.9899 + 0.6485 = 2.2041` for `S₂`.

AI-assisted (Claude). Credit @timlantin.
-/

namespace OMA.P158509

/-- The better assignment `{{1,2},{3,4},{5}}` (0-indexed labels). -/
def X : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]

theorem X_surjective : Function.Surjective X := by decide

theorem totalDistance_X : OMA.S_mo_158509.totalDistance X = 1.3556 := by
  simp [OMA.S_mo_158509.totalDistance, Fin.sum_univ_five, OMA.S_mo_158509.R, X]
  norm_num

theorem totalDistance_S₂ :
    OMA.S_mo_158509.totalDistance OMA.S_mo_158509.S₂ = 2.2041 := by
  simp [OMA.S_mo_158509.totalDistance, Fin.sum_univ_five, OMA.S_mo_158509.R,
    OMA.S_mo_158509.S₂]
  norm_num

end OMA.P158509

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158509.main) := by
  rintro ⟨-, h⟩
  have h1 := h OMA.P158509.X OMA.P158509.X_surjective
  rw [OMA.P158509.totalDistance_X, OMA.P158509.totalDistance_S₂] at h1
  norm_num at h1

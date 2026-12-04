import OMAStatements.S_mo_512682
import Mathlib

namespace OMA.MO512682
open OMA.S_mo_512682

/-- A crossed homomorphism with `f σ = (0,1,0,0,1)`, `f τ = (0,0,0,0,1)`. -/
def fc : DihedralGroup 3 → (Fin 5 → ℤ)
  | .r i => ![![0, 0, 0, 0, 0], ![1, 1, 0, 0, 0], ![0, 1, 0, 0, 0]] i
  | .sr i => ![![0, 1, 0, 0, 1], ![0, 0, 0, 0, 1], ![-1, 0, 0, 0, 1]] i

/-- The six matrices of `ρ`, written out. -/
def ρc : DihedralGroup 3 → Matrix (Fin 5) (Fin 5) ℤ
  | .r i => ![!![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1],
              !![0, -1, 0, 0, -1; 1, -1, 0, 0, 0; 0, 0, 0, -1, 0; 0, 0, 1, -1, 0; 0, 0, 0, 0, 1],
              !![-1, 1, 0, 0, -1; -1, 0, 0, 0, -1; 0, 0, -1, 1, 0; 0, 0, -1, 0, 0; 0, 0, 0, 0, 1]] i
  | .sr i => ![!![1, -1, 0, 0, 1; 0, -1, 0, 0, 0; 0, 0, 1, -1, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, -1],
               !![-1, 0, 0, 0, 0; -1, 1, 0, 0, 0; 0, 0, -1, 0, 0; 0, 0, -1, 1, 0; 0, 0, 0, 0, -1],
               !![0, 1, 0, 0, 1; 1, 0, 0, 0, 1; 0, 0, 0, 1, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, -1]] i

theorem ρ_eq : ∀ g, ρ g = ρc g := by
  decide

theorem fc_cocycle : ∀ g h, fc (g * h) = fc g + (ρc g).mulVec (fc h) := by
  decide

end OMA.MO512682

open OMA.S_mo_512682 OMA.MO512682 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512682.main) := by
  intro H
  obtain ⟨m, hm⟩ := H fc (fun g h => by rw [ρ_eq g]; exact fc_cocycle g h)
  -- At `τ`: the last coordinate would give `1 = -m 4 - m 4`, impossible in `ℤ`.
  have h1 := congrFun (hm (DihedralGroup.sr 1)) 4
  rw [ρ_eq] at h1
  have e1 : fc (DihedralGroup.sr 1) = ![0, 0, 0, 0, 1] := rfl
  have e2 : ρc (DihedralGroup.sr 1) =
      !![-1, 0, 0, 0, 0; -1, 1, 0, 0, 0; 0, 0, -1, 0, 0; 0, 0, -1, 1, 0; 0, 0, 0, 0, -1] := rfl
  rw [e1, e2] at h1
  simp [dotProduct, Fin.sum_univ_five] at h1
  omega

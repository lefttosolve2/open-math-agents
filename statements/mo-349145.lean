import Mathlib

namespace OMA.S_mo_349145

open Matrix

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

noncomputable def weight (i : Fin n) : ℝ := Real.sqrt (G.degree i)
noncomputable def walk : Matrix (Fin n) (Fin n) ℝ :=
  .of fun i j => if G.Adj i j then (G.degree i : ℝ)⁻¹ else 0
noncomputable def normalized : Matrix (Fin n) (Fin n) ℝ :=
  .of fun i j => if G.Adj i j then (weight G i * weight G j)⁻¹ else 0
noncomputable def scale (i : Fin n) : ℝ := if G.degree i = 0 then 1 else weight G i

theorem main :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (normalized G).IsSymm ∧ (∀ i, scale G i ≠ 0) ∧
      normalized G = diagonal (scale G) * walk G * diagonal (fun i => (scale G i)⁻¹) ∧
      normalized G *ᵥ weight G = weight G) ∧
    (∑ j, normalized (SimpleGraph.starGraph (0 : Fin 5)) 0 j) = 2 := by sorry

end OMA.S_mo_349145

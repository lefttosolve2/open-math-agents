import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Real.Sqrt

/-!
Projective simulation of the depolarized flagged Hesse measurement in dimension four.
The flag is a separate outcome on the fourth basis vector.
-/

namespace OMA.Physics.flagged_hesse_ququart_projective_simulability

open scoped BigOperators ComplexOrder

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

def isPOVM {α : Type} [Fintype α] (E : α → Mat) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ (∑ a, E a) = 1

noncomputable def depolarize {α : Type} (v : ℝ) (E : α → Mat) (a : α) : Mat :=
  (v : ℂ) • E a + (((1 - v : ℝ) : ℂ) * (E a).trace / 4) • (1 : Mat)

def isProjective {α : Type} [Fintype α] (P : α → Mat) : Prop :=
  (∀ a, (P a).IsHermitian ∧ P a * P a = P a) ∧
  (∀ a b, a ≠ b → P a * P b = 0) ∧ (∑ a, P a) = 1

def simulable {α : Type} [Fintype α] (M : α → Mat) : Prop :=
  ∃ (L : ℕ) (_ : 0 < L) (p : Fin L → ℝ) (P : Fin L → α → Mat),
    (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧ (∀ j, isProjective (P j)) ∧
    ∀ a, M a = ∑ j, (p j : ℂ) • P j a

noncomputable def omega : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

def basisVec (k : ℕ) (i : Fin 4) : ℂ := if i.val = k then 1 else 0

noncomputable def hesseVec (r k : Fin 3) (i : Fin 4) : ℂ :=
  basisVec ((r.val + 1) % 3) i - omega ^ k.val * basisVec ((r.val + 2) % 3) i

noncomputable def outer (u : Fin 4 → ℂ) : Mat := fun i j => u i * star (u j)

noncomputable def flaggedHesse : Option (Fin 3 × Fin 3) → Mat
  | none => outer (basisVec 3)
  | some (r, k) => (1 / 6 : ℂ) • outer (hesseVec r k)

/-- At every visibility at which the flagged Hesse measurement is simulable,
all finite-outcome ququart POVMs are simulable after the same depolarization. -/
theorem main : ∀ v ∈ Set.Icc (0 : ℝ) 1, simulable (depolarize v flaggedHesse) →
    ∀ (N : ℕ), 0 < N → ∀ E : Fin N → Mat, isPOVM E → simulable (depolarize v E) := by
  sorry

end OMA.Physics.flagged_hesse_ququart_projective_simulability

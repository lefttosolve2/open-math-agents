import Mathlib

/-!
# Quadrics through the union of a line and a locus

Yirmeyahu Kaminski, *Projective Variety Recovery from Unknown Linear Projections*,
Proposition 3.55 (Reduction to the line).
https://arxiv.org/abs/2504.16771

Use quadratic forms on homogeneous coordinates, with the projective line given by
an injective parametrization by two homogeneous coordinates. The set S consists
of vector representatives of the locus on which the ambient quadrics already vanish.
Restriction to the line gives a binary quadratic form. Its kernel, viewed among
ambient quadrics, is the space of quadrics through the union.
-/

namespace OMA.S_arxiv_2504_16771

noncomputable section

def quadricsThrough {V : Type*} [AddCommGroup V] [Module ℂ V] (S : Set V) :
    Submodule ℂ (QuadraticForm ℂ V) where
  carrier := {q | ∀ v ∈ S, q v = 0}
  zero_mem' := by intro v hv; rfl
  add_mem' := by
    intro p q hp hq v hv
    change p v + q v = 0
    rw [hp v hv, hq v hv, add_zero]
  smul_mem' := by
    intro a q hq v hv
    change a * q v = 0
    rw [hq v hv, mul_zero]

def restrictToLine {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Set V) (line : (Fin 2 → ℂ) →ₗ[ℂ] V) :
    quadricsThrough S →ₗ[ℂ] QuadraticForm ℂ (Fin 2 → ℂ) where
  toFun q := q.val.comp line
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl

theorem main : ∀ (m : ℕ) (S : Set (Fin (m + 1) → ℂ))
    (line : (Fin 2 → ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ)), Function.Injective line →
    quadricsThrough (Set.range line ∪ S) =
      (LinearMap.ker (restrictToLine S line)).map (quadricsThrough S).subtype ∧
    (quadricsThrough (Set.range line ∪ S) = ⊥ ↔
      Function.Injective (restrictToLine S line)) := by
  sorry

end
end OMA.S_arxiv_2504_16771

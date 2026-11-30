import Mathlib

/-!
# Can a generic rope exert the same force as a rope with loops?

Source: https://mathoverflow.net/questions/364543
Credit: @PRabahy

A rope in `ℝ³` is a sequence of points `γ = (x_1, …, x_m)`. Its `j`-th segment has direction
`τ_j = (x_{j+1} - x_j) / |x_{j+1} - x_j|`, and its force is the vector-valued measure
`F_γ = ∑_{j=1}^{m-1} τ_j (δ_{x_{j+1}} - δ_{x_j})`.
The rope `γ` is generic if its points are in general position: all distinct, no three collinear and
no four coplanar.

Question: if `γ` and `γ'` are two ropes with `F_γ = F_{γ'}` and `γ` is generic, must `γ'` be
generic as well?

Conventions. A rope is a list of points of `EuclideanSpace ℝ (Fin 3)`; consecutive points are
distinct, since otherwise the direction `τ_j` is undefined (the source's earlier question 364158,
which introduces these ropes, uses the same model). `F_γ` is a finite combination of Dirac masses,
so it is recorded as the function sending a point `z` to the vector mass `F_γ({z})`; two such
measures are equal exactly when these functions are equal. The source's follow-up "Question'"
(an explicit dense class of good ropes) is open-ended and not part of this statement.
-/

namespace OMA.S_mo_364543

/-- Points of `ℝ³`. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A rope: a sequence of points in which consecutive points are distinct. -/
def IsRope (γ : List E) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < γ.length), γ[i] ≠ γ[i + 1]

/-- The unit direction `(b - a) / |b - a|` of the segment from `a` to `b`. -/
noncomputable def direction (a b : E) : E :=
  ‖b - a‖⁻¹ • (b - a)

open Classical in
/-- The force `F_γ = ∑_j τ_j (δ_{x_{j+1}} - δ_{x_j})`, recorded as the vector mass it puts on each
point `z`. -/
noncomputable def force (γ : List E) (z : E) : E :=
  ((γ.zip γ.tail).map fun p =>
    ((if z = p.2 then (1 : ℝ) else 0) - (if z = p.1 then 1 else 0)) • direction p.1 p.2).sum

/-- `γ` is generic: its points are all distinct, no three are collinear and no four coplanar. -/
def IsGeneric (γ : List E) : Prop :=
  γ.Nodup ∧
  (∀ a ∈ γ, ∀ b ∈ γ, ∀ c ∈ γ, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set E)) ∧
  (∀ a ∈ γ, ∀ b ∈ γ, ∀ c ∈ γ, ∀ d ∈ γ, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ Coplanar ℝ ({a, b, c, d} : Set E))

/-- Two ropes with the same force, the first generic: the second is generic too. -/
theorem main : ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    force γ = force γ' → IsGeneric γ' := by
  sorry

end OMA.S_mo_364543

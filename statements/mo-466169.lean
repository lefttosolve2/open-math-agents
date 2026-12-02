import Mathlib

/-! Source: https://mathoverflow.net/questions/466169 -/

namespace OMA.S_mo_466169

def parity {d : ℕ} (v : Fin d → Bool) : ZMod 2 :=
  ∑ i, if v i then 1 else 0

/-- The natural direction of a cube edge changes exactly one zero bit
to one. -/
def upEdge {d : ℕ} (v w : Fin d → Bool) : Prop :=
  ∃ i : Fin d, v i = false ∧ w i = true ∧ ∀ j ≠ i, v j = w j

/-- At exactly half the vertices, the sharp lower bound for each of the
two proposed maximum-degree expressions is zero: the even-parity class
has half the vertices and its induced directed graph has no edges. -/
theorem main :
    ∀ n : ℕ,
      Fintype.card {v : Fin (n + 1) → Bool // parity v = 0} = 2 ^ n ∧
        ∀ v w : Fin (n + 1) → Bool, parity v = 0 → parity w = 0 → ¬ upEdge v w := by sorry

end OMA.S_mo_466169

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# A three-coloring obstruction for solving equations in the symmetric group

Source: https://mathoverflow.net/questions/198774
Credit: @thatoneguy006

For the question about a practical solver, it matters which solutions
are requested. Constant-free equations always have the all-identity
solution. Requiring a single designated generator to be nonidentity
already encodes graph three-colorability in the symmetric group on
three points. Each vertex gives a cube-one equation and each edge gives
a conjugation equation with its own conjugating variable.
-/

namespace OMA.S_mo_198774

abbrev S3 := Equiv.Perm (ZMod 3)

def system {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (anchor : S3) (vertex : V → S3),
    anchor ^ 3 = 1 ∧ anchor ≠ 1 ∧
      (∀ v, vertex v ^ 3 = 1) ∧
      ∀ v w, G.Adj v w → ∃ τ : S3, τ * (vertex v * (vertex w)⁻¹) * τ⁻¹ = anchor

theorem main :
    ∀ {V : Type*} (G : SimpleGraph V),
      (∃ color : V → ZMod 3, ∀ v w, G.Adj v w → color v ≠ color w) ↔ system G := by
  sorry

end OMA.S_mo_198774


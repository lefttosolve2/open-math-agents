import OMAStatements.S_mo_277642

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

/-!
# Finitely generated division rings and their centers

In finite dimension, the entries of the left multiplication matrices of a
finite generating set generate the center as a ring. A field finitely
generated as a ring is finite, so this gives the centrally finite case.
The remaining question is whether ring generation forces central finiteness.
-/

namespace OMA.R_mo_277642_R1

/-- Finite generation descends from a centrally finite division ring to its center. -/
def H1 : Prop :=
  ∀ (D : Type) [DivisionRing D] [Module.Finite (Subring.center D) D],
    Algebra.FiniteType ℤ D → Algebra.FiniteType ℤ (Subring.center D)

/-- A finite-dimensional division algebra over a center of finite type over ℤ is finite. -/
def H2 : Prop :=
  ∀ (D : Type) [DivisionRing D] [Module.Finite (Subring.center D) D],
    Algebra.FiniteType ℤ (Subring.center D) → Finite D

/-- Can finite ring generators force a division ring to have finite dimension over its center? -/
def H3 : Prop :=
  ∀ (D : Type) [DivisionRing D], Algebra.FiniteType ℤ D → Module.Finite (Subring.center D) D

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_277642.main := by
  intro descend finite central D _ fg
  have := central D fg
  exact finite D (descend D fg)

end OMA.R_mo_277642_R1

import FormalConjectures.ErdosProblems.«782»

/-! Reduction of Erdős Problem 782(ii) by induction on the Hilbert-cube dimension.  A
zero-dimensional cube is the base input; the remaining input is a uniform dimension-extension
construction for Hilbert cubes whose vertices are all squares.  This is complementary to the
small-dimension split R1 and the rational-square reduction R2. -/

namespace OMA.R_Erdos782_erdos_782_parts_ii_R3

/-- Base case: a zero-dimensional Hilbert cube consisting of a square. -/
def H1 : Prop :=
  ∃ (a : ℤ) (b : Fin 0 → ℤ),
    (∀ i, b i ≠ 0) ∧ Erdos782.hilbertCube a b ⊆ {n : ℤ | IsSquare n}

/-- Dimension-extension lifting: from a `d`-dimensional Hilbert cube of squares one can
construct a `(d + 1)`-dimensional Hilbert cube of squares. -/
def H2 : Prop :=
  ∀ d : ℕ,
    (∃ (a : ℤ) (b : Fin d → ℤ),
      (∀ i, b i ≠ 0) ∧ Erdos782.hilbertCube a b ⊆ {n : ℤ | IsSquare n}) →
    ∃ (a : ℤ) (b : Fin (d + 1) → ℤ),
      (∀ i, b i ≠ 0) ∧ Erdos782.hilbertCube a b ⊆ {n : ℤ | IsSquare n}

theorem main : H1 → H2 → type_of% @Erdos782.erdos_782.parts.ii := by
  intro hbase hstep d
  induction d with
  | zero => simpa [H1] using hbase
  | succ d ih => exact hstep d ih

end OMA.R_Erdos782_erdos_782_parts_ii_R3

import OMAStatements.S_mo_327324

namespace OMA.R_mo_327324_R1

open OMA.S_mo_327324

/-- Cover the boundary of a bounded strictly convex domain by disjoint cups. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ D : Set (Space n), D.Nonempty → IsOpen D →
    Bornology.IsBounded D → Convex ℝ D → StrictConvex ℝ (closure D) → CanPeel D

/-- Find a bounded convex domain for which disjoint cups cannot cover almost all of the boundary. -/
def H2 : Prop :=
  ∃ (n : ℕ) (D : Set (Space n)), 0 < n ∧ D.Nonempty ∧ IsOpen D ∧
    Bornology.IsBounded D ∧ Convex ℝ D ∧ ¬ CanPeel D

theorem main : H1 → H2 → type_of% @OMA.S_mo_327324.main :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_mo_327324_R1

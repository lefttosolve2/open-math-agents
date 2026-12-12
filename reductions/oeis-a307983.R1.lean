import OMAStatements.S_oeis_a307983

/-!
# Reduction oeis-a307983.R1 (7-Point Thomson Problem)

Splits `IsLeast {e | ∃ x : Fin 7 → ℝ^3, Injective x ∧ (∀ i, ‖x i‖ = 1) ∧ energy x = e} c`
into its two natural halves:
- `H1`: attainment of the energy `c = 1/2 + 5√2 (1 + √(1/2 + 1/√5))` by a 7-point
  unit-sphere configuration (the regular pentagonal bipyramid).
- `H2`: global lower bound `c ≤ energy x` for every injective 7-point configuration on `S²`.
-/

namespace OMA.R_oeis_a307983_R1

open OMA.S_oeis_a307983

/-- Attainment: some 7-point configuration on the unit sphere has Coulomb energy `c`. -/
def H1 : Prop :=
  ∃ x : Fin 7 → EuclideanSpace ℝ (Fin 3),
    Function.Injective x ∧ (∀ i, ‖x i‖ = 1) ∧ energy x = c

/-- Global lower bound: every injective 7-point configuration on the unit sphere
has Coulomb energy at least `c`. -/
def H2 : Prop :=
  ∀ x : Fin 7 → EuclideanSpace ℝ (Fin 3),
    Function.Injective x → (∀ i, ‖x i‖ = 1) → c ≤ energy x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307983.main := by
  intro h1 h2
  refine ⟨h1, ?_⟩
  rintro e ⟨x, hinj, hnorm, rfl⟩
  exact h2 x hinj hnorm

end OMA.R_oeis_a307983_R1

import FormalConjectures.Wikipedia.EulerBrick

-- Reduction EulerBrick.cuboidTwo.R1 of the Second Cuboid Conjecture
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Monic Degree-10 Factor-Degree (`1 ≤ deg g ≤ 5`) Reduction of the Second Cuboid Conjecture

Eliminates `Irreducible` on `ℤ[X]` from `EulerBrick.cuboidTwo`:
1. `H1`: **Monicity, Degree 10, & Monic-Factor Irreducibility Criterion in `ℤ[X]`** —
   for every `a, b : ℤ`, the second cuboid polynomial `P_{a, b}` is monic of degree `10`, and
   for ANY monic polynomial `P : ℤ[X]` of degree `10`, `Irreducible P` holds iff `P` admits no
   factorization `P = g * h` with monic `g, h : ℤ[X]` and `1 ≤ g.natDegree ≤ 5`.
2. `H2`: **No Low-Degree Monic Factor Core** — for all coprime positive `a ≠ b : ℕ`, `P_{a, b}`
   has no monic factorization `g * h = P_{a, b}` in `ℤ[X]` with `1 ≤ g.natDegree ≤ 5`.
-/

namespace OMA.R_EulerBrick_cuboidTwo_R1

open Polynomial

/-- The second cuboid polynomial is monic of degree 10, and any monic degree-10 polynomial in
`ℤ[X]` is irreducible iff it has no monic divisor of degree `1..5`. -/
def H1 : Prop :=
  (∀ a b : ℤ,
    let P : ℤ[X] :=
      X ^ 10 + C ((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2)) * X ^ 8
        + C (b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8) * X ^ 6
        - C (a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6
          + 4 * a ^ 4 * b ^ 4 + 10 * a ^ 6 * b ^ 2 + a ^ 8)) * X ^ 4
        - C (a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2)) * X ^ 2
        - C (b ^ 10 * a ^ 10)
    P.Monic ∧ P.natDegree = 10) ∧
  (∀ P : ℤ[X], P.Monic → P.natDegree = 10 →
    (∀ g h : ℤ[X], g.Monic → h.Monic → 1 ≤ g.natDegree → g.natDegree ≤ 5 → g * h ≠ P) →
    Irreducible P)

/-- Monic low-degree factor exclusion core for the second cuboid polynomial. -/
def H2 : Prop :=
  ∀ ⦃a b : ℕ⦄, a.Coprime b → 0 < a → 0 < b → a ≠ b →
    ∀ g h : ℤ[X], g.Monic → h.Monic → 1 ≤ g.natDegree → g.natDegree ≤ 5 →
      g * h ≠
        X ^ 10 + C ((2 * (b : ℤ) ^ 2 + (a : ℤ) ^ 2) * (3 * (b : ℤ) ^ 2 - 2 * (a : ℤ) ^ 2)) * X ^ 8
          + C ((b : ℤ) ^ 8 + 10 * (a : ℤ) ^ 2 * (b : ℤ) ^ 6 + 4 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4
            - 14 * (a : ℤ) ^ 6 * (b : ℤ) ^ 2 + (a : ℤ) ^ 8) * X ^ 6
          - C ((a : ℤ) ^ 2 * (b : ℤ) ^ 2 * ((b : ℤ) ^ 8 - 14 * (a : ℤ) ^ 2 * (b : ℤ) ^ 6
            + 4 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4 + 10 * (a : ℤ) ^ 6 * (b : ℤ) ^ 2 + (a : ℤ) ^ 8)) * X ^ 4
          - C ((a : ℤ) ^ 6 * (b : ℤ) ^ 6 * ((b : ℤ) ^ 2 + 2 * (a : ℤ) ^ 2)
            * (-2 * (b : ℤ) ^ 2 + 3 * (a : ℤ) ^ 2)) * X ^ 2
          - C ((b : ℤ) ^ 10 * (a : ℤ) ^ 10)

theorem main : H1 → H2 → type_of% @EulerBrick.cuboidTwo := by
  rintro ⟨hmon, hcrit⟩ hcore a b hcop ha hb hne
  obtain ⟨hm, hdeg⟩ := hmon a b
  exact hcrit _ hm hdeg (hcore hcop ha hb hne)

end OMA.R_EulerBrick_cuboidTwo_R1

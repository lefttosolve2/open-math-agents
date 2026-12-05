import Mathlib

/-!
# A084618: Maximum number of circles of area 1 that can be packed in a circle of area n.

Source: https://oeis.org/A084618
Credit: @Elroyper

The entry has offset 1 and gives 74 terms, noting that most are conjectural. We state those
values using the following convention. A unit-area circle has radius `1 / √π`. A packing of
`k` circles in a circle of area `n` has centres `c : Fin k → EuclideanSpace ℝ (Fin 2)` with
`‖c i‖ + 1 / √π ≤ √n`, and distinct centres are at least `2 / √π` apart.
-/

namespace OMA.S_oeis_a084618

/-- Radius of a circle of unit area. -/
noncomputable def radius : ℝ := 1 / Real.sqrt Real.pi

/-- `k` circles of unit area can be packed in a circle of area `n`. -/
def Packable (n k : ℕ) : Prop :=
  ∃ c : Fin k → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖c i‖ + radius ≤ Real.sqrt n) ∧
      ∀ i j, i ≠ j → 2 * radius ≤ dist (c i) (c j)

/-- Maximum number of unit-area circles packable in a circle of area `n`. -/
noncomputable def a (n : ℕ) : ℕ := sSup {k : ℕ | Packable n k}

/-- The 74 values listed by the OEIS entry. -/
def vals : List ℕ :=
  [1, 1, 1, 2, 3, 4, 4, 5, 7, 7,
   8, 8, 8, 9, 10, 11, 12, 13, 14, 14,
   15, 16, 17, 19, 19, 19, 20, 21, 21, 22,
   23, 24, 24, 26, 27, 27, 28, 29, 30, 31,
   31, 32, 33, 34, 35, 37, 37, 37, 38, 39,
   40, 40, 41, 42, 42, 43, 44, 45, 46, 47,
   48, 48, 49, 50, 51, 52, 53, 55, 55, 55,
   56, 57, 58, 59]

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 74 → a n = vals.getD (n - 1) 0 := by
  sorry

end OMA.S_oeis_a084618

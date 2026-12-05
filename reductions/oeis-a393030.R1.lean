import OMAStatements.S_oeis_a393030

-- Reduction oeis-a393030.R1 of A393030: numbers with exactly 3 ways as a sum of strictly increasing
-- bases with strictly decreasing exponents above 1, with the clause fixing the exponent of a
-- leading (1, x).
-- Credit: @g-wimmer
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a393030_R1

/-- The window `n <= 3000`: a number has exactly 3 admissible ways if and only if it is one of
the 123 published terms, whose largest is 1799. The published prefix is reproduced
elementwise by exact depth-first enumeration of `Rep`, including the leading `(1, x)` clause; the
admissible ways of writing 1799 are [(1, 8), (2, 7), (3, 6), (5, 4), (6, 3), (10, 2)], [(2, 6), (3, 5), (6, 4), (14, 2)], [(3, 5), (11, 3), (15, 2)]. -/
def H1 : Prop :=
  ∀ n : ℕ, n <= 3000 →
    (OMA.S_oeis_a393030.ways n = 3 ↔ n ∈ ({ 17, 25, 33, 44, 82, 89, 90, 92, 96, 100, 101, 107, 109, 116, 138, 141, 154, 160, 170,
 172, 180, 182, 185, 186, 190, 191, 195, 196, 197, 203, 204, 205, 207, 212, 217, 227, 238,
 253, 255, 261, 269, 271, 278, 280, 283, 284, 287, 300, 302, 315, 319, 329, 335, 341, 359,
 360, 373, 375, 376, 380, 387, 400, 403, 406, 411, 412, 416, 427, 436, 437, 438, 439, 456,
 467, 470, 475, 508, 510, 515, 531, 543, 550, 566, 583, 584, 592, 602, 635, 636, 659, 662,
 712, 717, 723, 751, 776, 799, 806, 847, 867, 892, 927, 935, 959, 991, 992, 1015, 1023,
 1031, 1056, 1087, 1094, 1127, 1151, 1158, 1183, 1311, 1318, 1319, 1351, 1407, 1663, 1799 } : Finset ℕ))

/-- The open tail: no number above 3000 has exactly 3 admissible ways. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → OMA.S_oeis_a393030.ways n ≠ 3

/-- Cheap and checkable: every term of the window is at most 1799. -/
def H3 : Prop :=
  ∀ n ∈ ({ 17, 25, 33, 44, 82, 89, 90, 92, 96, 100, 101, 107, 109, 116, 138, 141, 154, 160, 170,
 172, 180, 182, 185, 186, 190, 191, 195, 196, 197, 203, 204, 205, 207, 212, 217, 227, 238,
 253, 255, 261, 269, 271, 278, 280, 283, 284, 287, 300, 302, 315, 319, 329, 335, 341, 359,
 360, 373, 375, 376, 380, 387, 400, 403, 406, 411, 412, 416, 427, 436, 437, 438, 439, 456,
 467, 470, 475, 508, 510, 515, 531, 543, 550, 566, 583, 584, 592, 602, 635, 636, 659, 662,
 712, 717, 723, 751, 776, 799, 806, 847, 867, 892, 927, 935, 959, 991, 992, 1015, 1023,
 1031, 1056, 1087, 1094, 1127, 1151, 1158, 1183, 1311, 1318, 1319, 1351, 1407, 1663, 1799 } : Finset ℕ), n ≤ 1799

set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a393030.main := by
  intro h1 h2 h3
  refine' ⟨_, _⟩
  · exact (h1 1799 (by decide)).mpr (by decide)
  · intro n hn
    by_cases hw : n ≤ 3000
    · exact h3 n ((h1 n hw).mp hn)
    · exact absurd hn (h2 n (by omega))

end OMA.R_oeis_a393030_R1

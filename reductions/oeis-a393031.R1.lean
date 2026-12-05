import OMAStatements.S_oeis_a393031

-- Reduction oeis-a393031.R1 of A393031: numbers with exactly 4 ways as a sum of strictly increasing
-- bases with strictly decreasing exponents above 1, with the clause fixing the exponent of a
-- leading (1, x).
-- Credit: @g-wimmer
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a393031_R1

/-- The window `n <= 3000`: a number has exactly 4 admissible ways if and only if it is one of
the 127 published terms, whose largest is 1919. The published prefix is reproduced
elementwise by exact depth-first enumeration of `Rep`, including the leading `(1, x)` clause; the
admissible ways of writing 1919 are [(2, 5), (3, 4), (5, 3), (41, 2)], [(2, 7), (3, 3), (42, 2)], [(2, 9), (3, 5), (5, 4), (7, 3), (14, 2)], [(3, 5), (10, 3), (26, 2)]. -/
def H1 : Prop :=
  ∀ n : ℕ, n <= 3000 →
    (OMA.S_oeis_a393031.ways n = 4 ↔ n ∈ ({ 64, 65, 80, 97, 113, 114, 117, 130, 144, 153, 171, 193, 194, 202, 206, 233, 235, 239,
 245, 249, 250, 259, 260, 265, 270, 272, 277, 282, 305, 308, 313, 316, 317, 334, 343, 345,
 346, 347, 348, 372, 374, 377, 379, 386, 393, 394, 398, 404, 409, 410, 413, 424, 429, 430,
 431, 440, 451, 459, 460, 468, 476, 477, 478, 480, 492, 493, 494, 497, 501, 534, 539, 551,
 552, 558, 559, 560, 561, 565, 590, 598, 606, 615, 619, 639, 648, 665, 683, 699, 704, 726,
 734, 736, 750, 763, 766, 775, 830, 841, 845, 851, 871, 995, 998, 1003, 1008, 1063, 1096,
 1103, 1119, 1123, 1159, 1184, 1191, 1264, 1279, 1352, 1376, 1414, 1415, 1443, 1479, 1504,
 1607, 1632, 1798, 1862, 1919 } : Finset ℕ))

/-- The open tail: no number above 3000 has exactly 4 admissible ways. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → OMA.S_oeis_a393031.ways n ≠ 4

/-- Cheap and checkable: every term of the window is at most 1919. -/
def H3 : Prop :=
  ∀ n ∈ ({ 64, 65, 80, 97, 113, 114, 117, 130, 144, 153, 171, 193, 194, 202, 206, 233, 235, 239,
 245, 249, 250, 259, 260, 265, 270, 272, 277, 282, 305, 308, 313, 316, 317, 334, 343, 345,
 346, 347, 348, 372, 374, 377, 379, 386, 393, 394, 398, 404, 409, 410, 413, 424, 429, 430,
 431, 440, 451, 459, 460, 468, 476, 477, 478, 480, 492, 493, 494, 497, 501, 534, 539, 551,
 552, 558, 559, 560, 561, 565, 590, 598, 606, 615, 619, 639, 648, 665, 683, 699, 704, 726,
 734, 736, 750, 763, 766, 775, 830, 841, 845, 851, 871, 995, 998, 1003, 1008, 1063, 1096,
 1103, 1119, 1123, 1159, 1184, 1191, 1264, 1279, 1352, 1376, 1414, 1415, 1443, 1479, 1504,
 1607, 1632, 1798, 1862, 1919 } : Finset ℕ), n ≤ 1919

set_option maxRecDepth 200000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a393031.main := by
  intro h1 h2 h3
  refine' ⟨_, _⟩
  · exact (h1 1919 (by decide)).mpr (by decide)
  · intro n hn
    by_cases hw : n ≤ 3000
    · exact h3 n ((h1 n hw).mp hn)
    · exact absurd hn (h2 n (by omega))

end OMA.R_oeis_a393031_R1

import OMAReductions.R_oeis_a099501_R1
import Mathlib

/-!
Step `oeis-a099501.R1.H1`.

A099501 restricted to `n ≤ 30`: for each `1 ≤ n ≤ 30` an explicit set `S` of at most three
integers inside `[n^2 + 1, (n+1)^2 - 1]` is exhibited whose product is twice a square.
Membership, cardinality and the product identity are literal computations discharged by
`decide`.
-/

namespace OMA.TwiceSquareTripleFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c1 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (1 ^ 2 + 1) ((1 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({2} : Finset ℕ), by decide, by decide, by decide, ⟨1, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c2 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (2 ^ 2 + 1) ((2 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({8} : Finset ℕ), by decide, by decide, by decide, ⟨2, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c3 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (3 ^ 2 + 1) ((3 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({10, 12, 15} : Finset ℕ), by decide, by decide, by decide, ⟨30, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c4 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (4 ^ 2 + 1) ((4 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({18} : Finset ℕ), by decide, by decide, by decide, ⟨3, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c5 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (5 ^ 2 + 1) ((5 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({32} : Finset ℕ), by decide, by decide, by decide, ⟨4, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c6 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (6 ^ 2 + 1) ((6 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({40, 45} : Finset ℕ), by decide, by decide, by decide, ⟨30, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c7 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (7 ^ 2 + 1) ((7 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({50} : Finset ℕ), by decide, by decide, by decide, ⟨5, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c8 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (8 ^ 2 + 1) ((8 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({72} : Finset ℕ), by decide, by decide, by decide, ⟨6, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c9 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (9 ^ 2 + 1) ((9 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({98} : Finset ℕ), by decide, by decide, by decide, ⟨7, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c10 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (10 ^ 2 + 1) ((10 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({104, 117} : Finset ℕ), by decide, by decide, by decide, ⟨78, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c11 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (11 ^ 2 + 1) ((11 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({128} : Finset ℕ), by decide, by decide, by decide, ⟨8, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c12 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (12 ^ 2 + 1) ((12 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({162} : Finset ℕ), by decide, by decide, by decide, ⟨9, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c13 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (13 ^ 2 + 1) ((13 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({171, 180, 190} : Finset ℕ), by decide, by decide, by decide, ⟨1710, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c14 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (14 ^ 2 + 1) ((14 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({200} : Finset ℕ), by decide, by decide, by decide, ⟨10, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c15 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (15 ^ 2 + 1) ((15 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({242} : Finset ℕ), by decide, by decide, by decide, ⟨11, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c16 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (16 ^ 2 + 1) ((16 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({288} : Finset ℕ), by decide, by decide, by decide, ⟨12, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c17 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (17 ^ 2 + 1) ((17 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({294, 300} : Finset ℕ), by decide, by decide, by decide, ⟨210, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c18 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (18 ^ 2 + 1) ((18 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({338} : Finset ℕ), by decide, by decide, by decide, ⟨13, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c19 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (19 ^ 2 + 1) ((19 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({392} : Finset ℕ), by decide, by decide, by decide, ⟨14, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c20 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (20 ^ 2 + 1) ((20 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({406, 420, 435} : Finset ℕ), by decide, by decide, by decide, ⟨6090, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c21 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (21 ^ 2 + 1) ((21 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({450} : Finset ℕ), by decide, by decide, by decide, ⟨15, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c22 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (22 ^ 2 + 1) ((22 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({512} : Finset ℕ), by decide, by decide, by decide, ⟨16, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c23 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (23 ^ 2 + 1) ((23 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({539, 550} : Finset ℕ), by decide, by decide, by decide, ⟨385, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c24 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (24 ^ 2 + 1) ((24 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({578} : Finset ℕ), by decide, by decide, by decide, ⟨17, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c25 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (25 ^ 2 + 1) ((25 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({648} : Finset ℕ), by decide, by decide, by decide, ⟨18, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c26 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (26 ^ 2 + 1) ((26 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({722} : Finset ℕ), by decide, by decide, by decide, ⟨19, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c27 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (27 ^ 2 + 1) ((27 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({735, 750} : Finset ℕ), by decide, by decide, by decide, ⟨525, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c28 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (28 ^ 2 + 1) ((28 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({800} : Finset ℕ), by decide, by decide, by decide, ⟨20, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c29 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (29 ^ 2 + 1) ((29 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({882} : Finset ℕ), by decide, by decide, by decide, ⟨21, by decide⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c30 : ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (30 ^ 2 + 1) ((30 + 1) ^ 2 - 1) ∧
    S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 :=
  ⟨({931, 950} : Finset ℕ), by decide, by decide, by decide, ⟨665, by decide⟩⟩

end OMA.TwiceSquareTripleFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a099501_R1.H1 := by
  intro n h30 h1
  interval_cases n
  · exact OMA.TwiceSquareTripleFin.c1
  · exact OMA.TwiceSquareTripleFin.c2
  · exact OMA.TwiceSquareTripleFin.c3
  · exact OMA.TwiceSquareTripleFin.c4
  · exact OMA.TwiceSquareTripleFin.c5
  · exact OMA.TwiceSquareTripleFin.c6
  · exact OMA.TwiceSquareTripleFin.c7
  · exact OMA.TwiceSquareTripleFin.c8
  · exact OMA.TwiceSquareTripleFin.c9
  · exact OMA.TwiceSquareTripleFin.c10
  · exact OMA.TwiceSquareTripleFin.c11
  · exact OMA.TwiceSquareTripleFin.c12
  · exact OMA.TwiceSquareTripleFin.c13
  · exact OMA.TwiceSquareTripleFin.c14
  · exact OMA.TwiceSquareTripleFin.c15
  · exact OMA.TwiceSquareTripleFin.c16
  · exact OMA.TwiceSquareTripleFin.c17
  · exact OMA.TwiceSquareTripleFin.c18
  · exact OMA.TwiceSquareTripleFin.c19
  · exact OMA.TwiceSquareTripleFin.c20
  · exact OMA.TwiceSquareTripleFin.c21
  · exact OMA.TwiceSquareTripleFin.c22
  · exact OMA.TwiceSquareTripleFin.c23
  · exact OMA.TwiceSquareTripleFin.c24
  · exact OMA.TwiceSquareTripleFin.c25
  · exact OMA.TwiceSquareTripleFin.c26
  · exact OMA.TwiceSquareTripleFin.c27
  · exact OMA.TwiceSquareTripleFin.c28
  · exact OMA.TwiceSquareTripleFin.c29
  · exact OMA.TwiceSquareTripleFin.c30

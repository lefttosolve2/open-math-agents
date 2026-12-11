import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H1_R1
import Mathlib

/-!
# Step `Alspach…R1.H3.R1.H1.R1.H2.R1`: halve the finite range of even board sizes

`H2` of that reduction is the finite Alspach case: for **even** `n ≤ 14`, every perfect matching `I` of `K_n`, and
every multiset `m` of parts in `[3, n]` summing to the edge count of `K_n ⧵ I`, there is a cycle decomposition of
`K_n ⧵ I` whose cycle lengths are exactly `m`.

The range `Even n ∧ n ≤ 14` is the finite set `{2,4,6,8,10,12,14}`, so halving it at `n = 8` gives a genuine
division of the work:

* `H1` — `n ∈ {2,4,6,8}`;
* `H2` — `n ∈ {10,12,14}`.

Both halves are nonempty, disjoint and exhaustive. Each is a smaller finite enumeration — the number of perfect
matchings of `K_n` and of admissible multisets grows quickly with `n`, so splitting roughly cubes the search
space per branch rather than merely halving it. The conclusion is existential (an explicit cycle decomposition),
which is why the range of `n` — not the conclusion — is the correct axis. `main` is `by_cases` on `n ≤ 8`.
-/

-- Reduction AlspachConjecture.alspach_conjecture.R1.H3.R1.H1.R1.H2.R1 of step
-- AlspachConjecture.alspach_conjecture.R1.H3.R1.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H1_R1_H2_R1

open SimpleGraph Multiset AlspachConjecture
open scoped Classical

/-- The lower half `n ∈ {2,4,6,8}`. -/
def H1 : Prop :=
  ∀ (n : ℕ), Even n → n ≤ 8 →
    ∀ (I : (completeGraph (Fin n)).Subgraph), I.IsPerfectMatching →
    ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = n.choose 2 - n / 2 →
    ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C = m

/-- The upper half `n ∈ {10,12,14}`. -/
def H2 : Prop :=
  ∀ (n : ℕ), Even n → n ≤ 14 → 8 < n →
    ∀ (I : (completeGraph (Fin n)).Subgraph), I.IsPerfectMatching →
    ∀ m : Multiset ℕ, (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = n.choose 2 - n / 2 →
    ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C = m

theorem main : H1 → H2 →
    OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 n hev hle
  by_cases h : n ≤ 8
  · exact h1 n hev h
  · exact h2 n hev hle (by omega)

end OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H1_R1_H2_R1

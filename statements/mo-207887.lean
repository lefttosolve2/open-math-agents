import Mathlib

/-!
# On sentences true in all finite groups (revisited)

Source: https://mathoverflow.net/questions/207887
Credit: @synrize

Let `w` be a group word in the variables `x, y, z`, encoded as an element of the free group on
`Fin 3`.  Its value under a substitution `x |-> a`, `y |-> b`, `z |-> c` in a group `G` is
`wordEval w a b c`.

The source asks (in the question, continuing earlier work in which the cases with a single
variable on each side were settled positively by Kjos-Hanssen) whether, for a word `w`, validity
in every finite group implies validity in every group for the two sentences

(a) `forall x y, exists z, w x y z = 1`;
(b) `exists x, forall y z, w x y z = 1`.

The answer is recorded as unknown for both; the statement below is the conjunction of the two
open questions, with `w` ranging over all words in the three variables `x, y, z`.
-/

namespace OMA.S_mo_207887

/-- The value of the word `w` in the group `G` under the substitution `x |-> a`, `y |-> b`,
`z |-> c`.  The generators of the free group are indexed by `Fin 3`, and `0`, `1`, `2`
correspond to `x`, `y`, `z` respectively. -/
noncomputable def wordEval (w : FreeGroup (Fin 3)) {G : Type*} [Group G] (a b c : G) : G :=
  (FreeGroup.lift (fun i : Fin 3 => if i = 0 then a else if i = 1 then b else c)) w

/-- The two open questions of MathOverflow 207887: for every group word `w` in three variables,
if the sentence `(forall x y, exists z, w x y z = 1)` (respectively
`(exists x, forall y z, w x y z = 1)`) holds in every finite group, then it holds in every
group. -/
theorem main :
    ∀ (w : FreeGroup (Fin 3)),
      ((∀ (G : Type) [Group G] [Fintype G], ∀ x y : G, ∃ z : G, wordEval w x y z = 1) →
        ∀ (G : Type) [Group G], ∀ x y : G, ∃ z : G, wordEval w x y z = 1) ∧
      ((∀ (G : Type) [Group G] [Fintype G], ∃ x : G, ∀ y z : G, wordEval w x y z = 1) →
        ∀ (G : Type) [Group G], ∃ x : G, ∀ y z : G, wordEval w x y z = 1) := by
  sorry

end OMA.S_mo_207887

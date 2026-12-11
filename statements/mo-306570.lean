import Mathlib

/-!
# Co-cones in the Turing degrees

Source: https://mathoverflow.net/questions/306570 (Noah Schweber, 22 July 2018)
Credit: @zhoubobby

The cocone of a Turing degree `d` is `cc(d) = {c : c ≱_T d}` (so `d ∉ cc(d)`), viewed as a
partial order under `≤_T`. The question, in the form the asker singles out to give it focus:

  Are there nonzero Turing degrees with nonisomorphic cocones?

The statement below is the affirmative answer: there are nonzero Turing degrees `d`, `e` such
that `cc(d)` and `cc(e)` are not isomorphic as partial orders.

Formalization. The Turing degrees here are the classical ones, of sets of natural numbers.
Mathlib's `TuringDegree` is the partial order of degrees of partial functions `ℕ →. ℕ`
(relative partial recursiveness, `RecursiveIn`); a set `A ⊆ ℕ` is identified with its total
characteristic function `charFn A`, and `SetDegree` is the sub-partial-order of the degrees of
such functions, which is the usual partial order of the Turing degrees. The degree `0` is the
degree of the computable sets, `degOf ∅`. A cocone is ordered by the restriction of `≤_T`, and
"isomorphic" means order-isomorphic. (The source remarks that one could also give cocones
more structure, such as the join or the jump inherited from all degrees; that variant is not
stated here.)
-/

namespace OMA.S_mo_306570

/-- The characteristic function of `A ⊆ ℕ`, as a total function `ℕ →. ℕ` with values `0, 1`. -/
noncomputable def charFn (A : Set ℕ) : ℕ →. ℕ :=
  fun n => Part.some (A.indicator (fun _ => 1) n)

/-- The Turing degree of the set `A`. -/
noncomputable def degOf (A : Set ℕ) : TuringDegree :=
  toAntisymmetrization TuringReducible (charFn A)

/-- The Turing degrees of sets of natural numbers, with the order `≤_T`. -/
def SetDegree : Type := {d : TuringDegree // ∃ A : Set ℕ, d = degOf A}

noncomputable instance : PartialOrder SetDegree := Subtype.partialOrder _

/-- The degree `0` of the computable sets. -/
noncomputable def zero : SetDegree := ⟨degOf ∅, ∅, rfl⟩

/-- The cocone `cc(d) = {c : ¬ d ≤_T c}`, with the order inherited from `≤_T`. -/
def Cocone (d : SetDegree) : Type := {c : SetDegree // ¬ d ≤ c}

noncomputable instance (d : SetDegree) : PartialOrder (Cocone d) := Subtype.partialOrder _

/-- There are nonzero Turing degrees whose cocones are not isomorphic partial orders. -/
theorem main :
    ∃ d e : SetDegree, d ≠ zero ∧ e ≠ zero ∧ IsEmpty (Cocone d ≃o Cocone e) := by
  sorry

end OMA.S_mo_306570

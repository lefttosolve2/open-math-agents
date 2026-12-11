import OMAReductions.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1
import Mathlib

/-!
# Step `…stable-0-1-2-sorting.R1.H1`: the stable-partition specification, split by list shape

`H1` of that reduction is the specification of the recursive sort `f`:
`∀ x, f x = x.filter (· ≠ 2) ++ x.filter (· = 2)`.

The split is the **case analysis the induction actually needs**, and it is the one the R1 header already
describes ("the cons case with head 2 uses that every entry of the second filter is 2"):

* `H1` — the `nil` case: trivial shape of both filters;
* `H2` — the cons case with head `a ≠ 2`: the head stays in the first filter and the second is untouched;
* `H3` — the cons case with head `= 2`: the head leaves the first filter and joins the second.

These three exhaust `List (Fin 3)` and each consumes a different rewriting fact about `List.filter`, so they
are separate obligations rather than one induction in disguise.
-/

-- Reduction opg-linear-size-circuits-for-stable-0-1-2-sorting.R1.H1.R1 of step
-- opg-linear-size-circuits-for-stable-0-1-2-sorting.R1.H1
-- Credit: @thread3d

namespace OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1_H1_R1

open OMA.S_opg_linear_size_circuits_for_stable_0_1_2_sorting (f)

/-- The empty list. -/
def H1 : Prop :=
  f [] = [].filter (fun a => decide (a ≠ 2)) ++ [].filter (fun a => decide (a = 2))

/-- A head that is not `2`: it stays in the first filter. -/
def H2 : Prop :=
  ∀ (a : Fin 3) (xs : List (Fin 3)), a ≠ 2 →
    f (a :: xs) = (a :: xs).filter (fun b => decide (b ≠ 2)) ++
      (a :: xs).filter (fun b => decide (b = 2))

/-- A head equal to `2`: it moves to the second filter. -/
def H3 : Prop :=
  ∀ (a : Fin 3) (xs : List (Fin 3)), a = 2 →
    f (a :: xs) = (a :: xs).filter (fun b => decide (b ≠ 2)) ++
      (a :: xs).filter (fun b => decide (b = 2))

theorem main : H1 → H2 → H3 →
    OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1.H1 := by
  intro h1 h2 h3 x
  match x with
  | [] => exact h1
  | a :: xs =>
    by_cases ha : a = 2
    · exact h3 a xs ha
    · exact h2 a xs ha

end OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1_H1_R1

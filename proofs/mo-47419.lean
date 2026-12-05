import OMAStatements.S_mo_47419
import Mathlib

/-!
Poonen's family `𝒜³` on the ground set `{0, …, 8}`: with `K = {0, 1, 2}` and `R = {3, …, 8}`,
it consists of `K`, the sets `S ∪ (R \ {r})` for `S ∈ {∅, {i}, K}` and `r` one of the two
elements `2i + 3, 2i + 4` attached to `i ∈ K`, and the sets `S ∪ R` for `S ⊆ K`. It has 27
members, is union-closed, its unique smallest non-empty member is `K`, and each element of `K`
lies in only 13 members.
All three properties are checked by `decide`, as in the merged proof.
-/

def fam : Finset (Finset (Fin 9)) :=
  {{0, 1, 2}, {3, 4, 5, 6, 7}, {3, 4, 5, 6, 8}, {3, 4, 5, 7, 8}, {3, 4, 6, 7, 8},
    {3, 5, 6, 7, 8}, {4, 5, 6, 7, 8}, {0, 3, 5, 6, 7, 8}, {0, 4, 5, 6, 7, 8},
    {1, 3, 4, 5, 7, 8}, {1, 3, 4, 6, 7, 8}, {2, 3, 4, 5, 6, 7}, {2, 3, 4, 5, 6, 8},
    {3, 4, 5, 6, 7, 8}, {0, 3, 4, 5, 6, 7, 8}, {1, 3, 4, 5, 6, 7, 8}, {2, 3, 4, 5, 6, 7, 8},
    {0, 1, 2, 3, 4, 5, 6, 7}, {0, 1, 2, 3, 4, 5, 6, 8}, {0, 1, 2, 3, 4, 5, 7, 8},
    {0, 1, 2, 3, 4, 6, 7, 8}, {0, 1, 2, 3, 5, 6, 7, 8}, {0, 1, 2, 4, 5, 6, 7, 8},
    {0, 1, 3, 4, 5, 6, 7, 8}, {0, 2, 3, 4, 5, 6, 7, 8}, {1, 2, 3, 4, 5, 6, 7, 8},
    {0, 1, 2, 3, 4, 5, 6, 7, 8}}

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_47419.main := fun h =>
  absurd (h 9 fam (by decide +kernel) {0, 1, 2} (by decide) (by decide) (by decide)) (by decide)

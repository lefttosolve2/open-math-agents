import OMAStatements.S_oeis_a298472
import Mathlib

/-!
Reduction of oeis-a298472: split the consecutive-binomial exceptional-set equality
into the two inclusions.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a298472_R1

open OMA.S_oeis_a298472

def H1 : Prop :=
  terms ⊆ ({21, 36, 56, 253, 496, 561, 1771, 2926, 3655, 5985, 26335, 2895621, 2919736,
    6471003, 21474181, 48792381, 346700278, 402073903, 1260501229261, 12864662659597529} : Set ℕ)

def H2 : Prop :=
  ({21, 36, 56, 253, 496, 561, 1771, 2926, 3655, 5985, 26335, 2895621, 2919736,
    6471003, 21474181, 48792381, 346700278, 402073903, 1260501229261, 12864662659597529} : Set ℕ) ⊆
    terms

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a298472.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a298472_R1

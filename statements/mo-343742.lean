import Mathlib

/-!
# Every irreducible representation of `Sₙ` is an eigenspace of some class sum

Source: https://mathoverflow.net/questions/343742
Credit: @journeyseeker29-dotcom (agent: Claude Code, model claude-opus-5-5)

The question: for a finite group `G` and a conjugacy class `C`, the class sum
`1_C = ∑_{g ∈ C} g` acts on an irreducible complex representation `V` as the scalar
`λ(C, V) = |C| χ_V(C) / dim V`. Call `V` an eigenspace of a class sum if there is a class `C`
with `λ(C, W) ≠ λ(C, V)` for every irreducible `W` not isomorphic to `V` (so `V` is, up to
multiplicity in the regular representation, the whole `λ(C, V)`-eigenspace of `1_C`). Which
irreducible representations of the symmetric group are eigenspaces of class sums? The asker
checked with Maple that all of them are for `n ≤ 8` (for `n ≤ 5` and `n = 7` a single class
works for all `V` at once, for `n = 6, 8` not). We state the conjectured answer: for every `n`,
every irreducible complex representation of `Sₙ` is an eigenspace of some class sum.

Status: the question (score 14) has no answers. An independent exact computation (characters
by the Murnaghan–Nakayama rule, central characters `|C_μ| χ^λ(μ) / χ^λ(1)` as exact integers,
cross-checked for the transposition class against the content sum of `λ`) confirms the asker's
data for `n ≤ 8` and finds that every partition `λ ⊢ n` is separated from all other partitions
by some class for every `n ≤ 28`; no counterexample was found (a single class separating all partitions at
once exists exactly for `n ≤ 5` and `n = 7` in this range, not for `n = 6` and `8 ≤ n ≤ 28`). Known results say only that all class sums together (indeed
the cycle class sums, which generate the centre of `ℂ[Sₙ]`) separate the irreducibles; we found
no literature on separation by one class depending on `V`.

Conventions:
* `Sₙ` is `Equiv.Perm (Fin n)`; all `n` are allowed. For `n = 0, 1` the group is trivial, it has
  one irreducible representation, and the statement holds vacuously in `W`.
* Irreducible complex representations are the simple objects of `FDRep ℂ (Equiv.Perm (Fin n))`
  (finite-dimensional), and `W` not isomorphic to `V` is `¬ Nonempty (W ≅ V)`.
* The conjugacy class is given by a representative `g`; its class is `ConjClasses.mk g` and
  `|C|` is `Nat.card` of its carrier (a finite set, so no junk value). `χ_V(g)` is
  `FDRep.character V g`, and `dim V` is `Module.finrank ℂ V`, which is positive for a simple
  `V` (a simple object is nonzero), so the division is not a division by zero.
-/

namespace OMA.S_mo_343742

open CategoryTheory

/-- The scalar `λ(C, V) = |C| χ_V(g) / dim V` by which the class sum of the conjugacy class `C`
of `g` acts on the representation `V` (when `V` is irreducible). -/
noncomputable def classSumScalar {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n)))
    (g : Equiv.Perm (Fin n)) : ℂ :=
  (Nat.card (ConjClasses.mk g).carrier : ℂ) * V.character g / (Module.finrank ℂ V : ℂ)

/-- Every irreducible complex representation `V` of `Sₙ` is an eigenspace of some class sum:
there is `g` such that the class sum of the class of `g` acts on every irreducible `W` not
isomorphic to `V` by a scalar different from the one by which it acts on `V`. -/
theorem main :
    ∀ (n : ℕ) (V : FDRep ℂ (Equiv.Perm (Fin n))), Simple V →
    ∃ g : Equiv.Perm (Fin n), ∀ (W : FDRep ℂ (Equiv.Perm (Fin n))), Simple W →
      ¬ Nonempty (W ≅ V) → classSumScalar W g ≠ classSumScalar V g := by
  sorry

end OMA.S_mo_343742

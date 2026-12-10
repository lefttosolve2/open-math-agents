import OMAStatements.S_oeis_a131394

-- Reduction oeis-a131394.R1 of A131394: Conjectured permutation of the integers using Rule 2 with A131393(1)=1.
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Injectivity and surjectivity of A131394, separated

The OEIS conjecture is that the displacement sequence `d` of A131394 is a permutation of the
integers, and the pinned statement (`OMA.S_oeis_a131394.main`) is stated as the conjunction
`Function.Injective d ∧ Function.Surjective d` of the two halves of that.

The halves are genuinely different work:

* `H1` (injectivity): no displacement repeats. The rule already forbids a repeat of a displacement
  in `deltas`, so the content is that the reconstruction keeps the *trajectory* consistent: two
  different indices cannot yield the same `delta` even though only one step's displacement is
  excluded at a time.
* `H2` (surjectivity): every integer occurs as a displacement. The rule only excludes finitely many
  displacements at each step, so the content is that neither the sign pattern nor the "after a
  negative displacement the next one is smaller" clause traps the sequence in a half-line, i.e.
  that `sInf {h | upOK s h}` stays finite (and the downward branch keeps being taken).

Neither half implies the other, so a proof or refutation of one of them now closes its own step.
-/

namespace OMA.R_oeis_a131394_R1

open OMA.S_oeis_a131394

/-- No integer occurs twice among the displacements `d 0, d 1, d 2, ...`. -/
def H1 : Prop :=
  Function.Injective d

/-- Every integer occurs among the displacements `d 0, d 1, d 2, ...`. -/
def H2 : Prop :=
  Function.Surjective d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131394.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a131394_R1

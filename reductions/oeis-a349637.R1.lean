import OMAStatements.S_oeis_a349637

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a349637.R1: the nonsquare permutation split into codomain, distinctness and range

A349637: `a(1) = 2`; each later term is the smallest positive nonsquare not used earlier such
that the sets of partial quotients in the periods of the continued fractions of `sqrt(a(n))` and
`sqrt(a(n-1))` are disjoint. The entry conjectures that the sequence is a permutation of the
positive nonsquares, stated as `Set.BijOn a (Set.Ici 1) {m | 0 < m ∧ ¬ IsSquare m}`.

* `H1` (codomain): every term is a positive nonsquare — the `sInf` over admissible nonsquares is
  attained, so no junk value 0 enters the sequence.
* `H2` (distinctness): each term is chosen outside the earlier list.
* `H3` (range): every positive nonsquare occurs. This is the open core: a candidate is excluded
  only when its period shares a number with the previous term's period, and nothing known rules
  out a fixed nonsquare being excluded forever.

`main` repacks `Set.BijOn`.
-/

namespace OMA.R_oeis_a349637_R1

open OMA.S_oeis_a349637

/-- Every term is a positive nonsquare, so `sInf` is attained inside the codomain. -/
def H1 : Prop :=
  Set.MapsTo a (Set.Ici 1) {m : ℕ | 0 < m ∧ ¬ IsSquare m}

/-- No value repeats: each term is new. -/
def H2 : Prop :=
  Set.InjOn a (Set.Ici 1)

/-- Every positive nonsquare occurs. This is the open core. -/
def H3 : Prop :=
  Set.SurjOn a (Set.Ici 1) {m : ℕ | 0 < m ∧ ¬ IsSquare m}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a349637.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a349637_R1

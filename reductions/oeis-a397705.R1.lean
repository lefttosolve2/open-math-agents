import OMAStatements.S_oeis_a397705

-- Reduction oeis-a397705.R1 of A397705: odd m > 5 with no m = p + 2q, p and q prime, p <= q,
-- granting Lemoine's conjecture.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a397705_R1

/-- Granting Lemoine, no odd number above 167 is an exception (the open core). -/
def H1 : Prop :=
  _root_.OMA.S_oeis_a397705.Lemoine → ∀ m : ℕ, _root_.OMA.S_oeis_a397705.IsException m → (m = 7 ∨ m = 11 ∨ m = 23 ∨ m = 35 ∨ m = 83 ∨ m = 167)

/-- Each of the six listed numbers really is an exception (a finite check: the candidate q
already ranges over Finset.Icc 2 m, so each value is one decidable sweep). -/
def H2 : Prop :=
  ∀ m : ℕ, (m = 7 ∨ m = 11 ∨ m = 23 ∨ m = 35 ∨ m = 83 ∨ m = 167) → _root_.OMA.S_oeis_a397705.IsException m

set_option maxRecDepth 1000000 in
lemma h2_true : H2 := by
  intro m hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [_root_.OMA.S_oeis_a397705.IsException, _root_.OMA.S_oeis_a397705.primePair] <;>
    decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397705.main := by
  intro h1 h2 hl
  ext m
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 hl m h, fun h => h2 m h⟩

end OMA.R_oeis_a397705_R1

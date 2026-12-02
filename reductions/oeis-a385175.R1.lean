import OMAStatements.S_oeis_a385175

/-!
# Reduction oeis-a385175.R1 of A385175

Split the conjecture of A385175 (the largest cube with all digits nonzero and at most three
distinct digits is `3163316636166336 = 146796 ^ 3`) into a bounded finite verification and
the remaining general range.

`H1` is an exhaustive finite check of all `x <= 200000`; since `200000 ^ 3 = 8000000000000000`
exceeds the conjectured maximum, this is not implied by monotonicity alone.
`H2` covers the tail `200000 < x`, where new cubes keep appearing and a genuine argument
(for example a digit-count or modular obstruction) is required.
-/

namespace OMA.R_oeis_a385175_R1

/-- Every `x` up to `200000` whose cube has no zero digit and at most three distinct digits
has cube at most `146796 ^ 3`. Finite, computationally checkable statement. -/
def H1 : Prop := ∀ x : ℕ, x ≤ 200000 → 0 ∉ Nat.digits 10 (x ^ 3) →
  (Nat.digits 10 (x ^ 3)).toFinset.card ≤ 3 → x ^ 3 ≤ 3163316636166336

/-- The remaining range: no `x > 200000` has a cube with all digits nonzero and at most three
distinct digits and exceeding `146796 ^ 3`. -/
def H2 : Prop := ∀ x : ℕ, 200000 < x → 0 ∉ Nat.digits 10 (x ^ 3) →
  (Nat.digits 10 (x ^ 3)).toFinset.card ≤ 3 → x ^ 3 ≤ 3163316636166336

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385175.main := by
  intro h1 h2 x h0 hc
  by_cases hx : x ≤ 200000
  · exact h1 x hx h0 hc
  · exact h2 x (by omega) h0 hc

end OMA.R_oeis_a385175_R1

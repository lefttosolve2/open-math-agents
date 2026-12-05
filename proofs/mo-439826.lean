import OMAStatements.S_mo_439826

/-!
# Proof for MathOverflow 439826

In the rank-two sublattice `v 1 = 2 * v 0`, `v 3 = -2 * v 2` of `U ⊕ U`, the quadratic form
evaluates to `2 * (v 0 * (2 * v 0) + v 2 * (-2 * v 2)) = 4 * (v 0 ^ 2 - v 2 ^ 2)`, which is
divisible by `4` and hence cannot equal `-2`. Primitivity follows immediately by cancelling the
nonzero integer factor `m`.
-/

/-- Proof of `OMA.S_mo_439826.main`: the rank-two sublattice `(a, 2a, b, -2b)` in `U ⊕ U` is
primitive and represents no vector of norm `-2`. -/
theorem OMA.solution : type_of% @OMA.S_mo_439826.main := by
  constructor
  · intro v h1 h3
    rw [h1, h3]
    have hmul : 2 * (v 0 * (2 * v 0) + v 2 * (-2 * v 2)) = 4 * (v 0 ^ 2 - v 2 ^ 2) := by ring
    rw [hmul]
    omega
  · intro m hm v h1 h3
    constructor
    · apply mul_left_cancel₀ hm
      linarith
    · apply mul_left_cancel₀ hm
      linarith

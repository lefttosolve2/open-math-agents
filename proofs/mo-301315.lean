import OMAStatements.S_mo_301315

-- Problem: The displayed divisor average need not be a square indicator
-- Upstream: formal-conjectures statements/mo-301315.lean:0 (declaration OMA.S_mo_301315.main)
-- Credit: @User0000003 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- `psi 9 2` is the average over the divisors `1, 3, 9` of the Jacobi symbols `J(2 | d)`, divided
-- by `2 ^ 1`: those symbols are `1, -1, 1`, so the average is `1 / 2`.  The second half is a
-- finite computation over the nine elements of `ZMod 9`, where the squares are `0, 1, 4, 7`.

theorem OMA.solution : type_of% @OMA.S_mo_301315.main := by
  constructor
  · have hd : (9 : ℕ).divisors = {1, 3, 9} := by decide
    have hp : (9 : ℕ).primeFactors = {3} := by
      have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
      rw [h9, Nat.primeFactors_pow 3 (by norm_num),
        Nat.Prime.primeFactors (by norm_num : Nat.Prime 3)]
    simp only [OMA.S_mo_301315.psi, hd, hp]
    norm_num
  · decide

import OMAStatements.S_oeis_a068828
import Mathlib

/-!
# A068828: the claimed equivalence fails at N = p = q = r = 0 (the claim is false)

Statement. The Lean statement says: for all natural numbers N, p, q, r, if p < q, q < r, r < N,
p, q, r are prime, and no prime s satisfies p < s < r, then q*q <= p*r; and this implication is
equivalent to 2q < p + r. (In Lean the arrow binds tighter than the if-and-only-if, so the
equivalence is the outermost connective: (hypotheses -> q*q <= p*r) <-> 2q < p+r.)

The claim is false. Counterexample at N = p = q = r = 0:

1. The hypothesis p < q reads 0 < 0, which is false. So the implication from the hypotheses to
   q*q <= p*r holds vacuously, and the left side of the equivalence is true.
2. The right side is 2*0 < 0 + 0, that is 0 < 0, which is false.
3. So the equivalence reads True <-> False, which is false. The claim fails.
-/

namespace OMA.S_oeis_a068828

/-- Step 2: at p = q = 0 the right-hand side 2q < p + r is 0 < 0 (with r = 0), which is false. -/
lemma rhs_zero : ¬ (2 * (0 : ℕ) < 0 + 0) := by
  norm_num

end OMA.S_oeis_a068828

open OMA.S_oeis_a068828 in
/-- Step 3: the equivalence at N = p = q = r = 0 has a true left side and a false right side. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a068828.main) := by
  intro h
  -- Evaluate the claim at N = p = q = r = 0.
  have h0 := h 0 0 0 0
  -- Step 1: the hypothesis 0 < 0 is false, so the left side is true.
  -- Step 2 (rhs_zero): the right side is false. So h0 is True <-> False, which simp reduces to False.
  simp [rhs_zero] at h0

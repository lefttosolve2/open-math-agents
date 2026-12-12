import Lean.Elab.Tactic.Omega

namespace TernarySignedErrors

theorem nearest_integer_update (z nextZ e nextE m nextM : Int)
    (step : 3 * nextZ = 4 * z + e)
    (nearest : 3 * m = z + e) (nextNearest : 3 * nextM = nextZ + nextE) :
    3 * nextM - 4 * m = nextE - e := by omega

-- The fractional remainders and the bit use a common denominator.
theorem signed_error_identity (r nextR bit : Int)
    (step : 3 * nextR = 4 * r - bit) :
    3 * (nextR - r) = r - bit := by omega

def partialSum (v : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => partialSum v n + v n

theorem signed_error_sum (r v : Nat → Int)
    (step : ∀ t, v t = r (t+1) - r t) (n : Nat) :
    partialSum v n = r n - r 0 := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    change partialSum v n + v n = r (n+1) - r 0
    rw [ih, step n]
    omega

#print axioms nearest_integer_update
#print axioms signed_error_identity
#print axioms signed_error_sum

end TernarySignedErrors

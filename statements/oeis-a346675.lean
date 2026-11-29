import Mathlib

/-!
# Gaps after runs of three primes ending in twins

Source: https://oeis.org/A346675
Credit: @stoyanov-x

OEIS A088176 lists primes whose preceding prime is the greater member of a
twin-prime pair. OEIS A346675 gives the differences between consecutive terms
of A088176 and conjectures that every occurring value greater than four occurs
at least twice.
-/

namespace OMA.S_oeis_a346675

/-- The largest prime strictly below `p`. -/
noncomputable def previousPrime (p : ℕ) : ℕ :=
  sSup {q : ℕ | q < p ∧ q.Prime}

/-- A prime whose preceding prime is the greater member of a twin-prime pair. -/
def isA088176 (p : ℕ) : Prop :=
  p.Prime ∧ (previousPrime p - 2).Prime

/-- The increasing enumeration of OEIS A088176. -/
noncomputable def base (k : ℕ) : ℕ :=
  by
    classical
    exact Nat.nth isA088176 k

/-- The `k`-th consecutive gap in OEIS A088176. -/
noncomputable def gap (k : ℕ) : ℕ :=
  base (k + 1) - base k

/-- **OEIS A346675 conjecture.** Every even occurring gap greater than four
appears at least twice. -/
theorem main :
    ∀ d : ℕ, 4 < d → Even d → 2 ≤ {k : ℕ | gap k = d}.ncard := by
  sorry

end OMA.S_oeis_a346675

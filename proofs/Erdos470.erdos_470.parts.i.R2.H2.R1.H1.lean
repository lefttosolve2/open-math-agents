import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R1
import Mathlib

/-! # Erdos470 part (i), reduction R2.H2.R1, hypothesis H1

The balance-diagnostic equivalence: for a deficient odd core with divisor sum
`s`, deficit `D`, factor pair `x*y = s*(s+D) - D*E` (excess `E`), and the two
prospective primes recovered as `p = (s+x)/D`, `q = (s+y)/D`, the factor-pair
equation `x*y + D*E = s*(s+D)` holds exactly when the two-prime-extension
balance equation `s*((p+1)*(q+1)) = (s+D)*(p*q) + E` holds. Substituting
`x = D*p - s` and `y = D*q - s`, both sides reduce to `E = s + p*s + q*s - D*p*q`;
the equivalence is the ring identity
`D * (s*((p+1)*(q+1)) - ((s+D)*(p*q)+E)) = -((x*y+D*E) - s*(s+D))`
together with cancellation of the positive factor `D`.
-/

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R1.H1 := by
  intro s D x y p q E hD hdx hdy
  have hx : x = D*p - s := by linarith
  have hy : y = D*q - s := by linarith
  have key : D * (s*((p+1)*(q+1)) - ((s+D)*(p*q)+E))
      + ((x*y + D*E) - s*(s+D)) = 0 := by
    rw [hx, hy]; ring
  have hDne : D ≠ 0 := by omega
  constructor
  · intro h
    have hz : x*y + D*E - s*(s+D) = 0 := sub_eq_zero.mpr h
    rw [hz, add_zero] at key
    rcases mul_eq_zero.mp key with h0 | h0
    · omega
    · exact sub_eq_zero.mp h0
  · intro h
    have hz : s*((p+1)*(q+1)) - ((s+D)*(p*q)+E) = 0 := sub_eq_zero.mpr h
    rw [hz, mul_zero, zero_add] at key
    exact sub_eq_zero.mp key

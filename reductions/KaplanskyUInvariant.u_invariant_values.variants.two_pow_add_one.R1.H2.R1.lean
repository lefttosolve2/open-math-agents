import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_two_pow_add_one_R1
import Mathlib

/-! Split at the least r at or above 3. -/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_two_pow_add_one_R1_H2_R1

open KaplanskyUInvariant

def H1 : Prop := ∀ r : ℕ, 3 ≤ r → r = 3 → IsUInvariant (2 ^ r + 1) → IsUInvariant (2 ^ (r + 1) + 1)
def H2 : Prop := ∀ r : ℕ, 3 ≤ r → r ≠ 3 → IsUInvariant (2 ^ r + 1) → IsUInvariant (2 ^ (r + 1) + 1)
theorem main : H1 → H2 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_two_pow_add_one_R1.H2 := by
  intro hA hB r hr his
  by_cases h : r = 3
  · exact hA r hr h his
  · exact hB r hr h his
end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_two_pow_add_one_R1_H2_R1

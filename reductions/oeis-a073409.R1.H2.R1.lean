import OMAReductions.R_oeis_a073409_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a073409_R1_H2_R1

open OMA.S_oeis_a073409

def H1 : Prop := ∀ n : ℕ, 0 < n → n = 1 → ∀ r ∈ {r : ℕ | r.Prime ∧ r ≤ 2*n+1 ∧
        ((r:ℤ)*(bernoulli (2*n)).num ≡ -((bernoulli (2*n)).den:ℤ) [ZMOD (r:ℤ)^2])}, r ≤ a n
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≠ 1 → ∀ r ∈ {r : ℕ | r.Prime ∧ r ≤ 2*n+1 ∧
        ((r:ℤ)*(bernoulli (2*n)).num ≡ -((bernoulli (2*n)).den:ℤ) [ZMOD (r:ℤ)^2])}, r ≤ a n
theorem main : H1 → H2 → OMA.R_oeis_a073409_R1.H2 := by
  intro hA hB n hn
  by_cases h : n = 1
  · exact hA n hn h
  · exact hB n hn h
end OMA.R_oeis_a073409_R1_H2_R1

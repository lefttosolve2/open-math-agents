import OMAReductions.R_oeis_a368546_R1
import Mathlib
namespace OMA.R_oeis_a368546_R1_H1_R1

open OMA.S_oeis_a368546
def H1 : Prop := ∀ a b c a' b' : ℕ, c ≤ 13 → a ≤ b → b ≤ c → a' ≤ b' → b' ≤ c →
    IsMarkov a b c → IsMarkov a' b' c → a = a'
def H2 : Prop := ∀ a b c a' b' : ℕ, c ≤ 13 → a ≤ b → b ≤ c → a' ≤ b' → b' ≤ c →
    IsMarkov a b c → IsMarkov a' b' c → b = b'
theorem main : H1 → H2 → OMA.R_oeis_a368546_R1.H1 := by
  intro h1 h2 a b c a' b' hc hab hbc ha'b' hb'c hm hm'
  exact ⟨h1 a b c a' b' hc hab hbc ha'b' hb'c hm hm',
         h2 a b c a' b' hc hab hbc ha'b' hb'c hm hm'⟩
end OMA.R_oeis_a368546_R1_H1_R1

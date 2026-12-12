import OMAReductions.R_oeis_a360930_R1
import Mathlib

/-! Split of the non-expressibility claim at its odd boundary. -/

namespace OMA.R_oeis_a360930_R1_H1_R1

open OMA.S_oeis_a360930

def H1 : Prop := ¬ Expressible 772277 ∧ ∀ n : ℕ, n % 2 = 1 → 772277 < n → n ≤ 772299 → n = 772279 → Expressible n
def H2 : Prop := ¬ Expressible 772277 ∧ ∀ n : ℕ, n % 2 = 1 → 772277 < n → n ≤ 772299 → n ≠ 772279 → Expressible n
theorem main : H1 → H2 → OMA.R_oeis_a360930_R1.H1 := by
  intro h1 h2
  exact ⟨h1.1, fun n hodd hb hu => by
    by_cases h : n = 772279
    · exact h1.2 n hodd hb hu h
    · exact h2.2 n hodd hb hu h⟩
end OMA.R_oeis_a360930_R1_H1_R1

import OMAReductions.R_oeis_a360930_R1
import Mathlib
namespace OMA.R_oeis_a360930_R1_H2_R1
open OMA.S_oeis_a360930
def H1 : Prop := ∀ n : ℕ, n % 2 = 1 → 772299 < n → n = 772301 → Expressible n
def H2 : Prop := ∀ n : ℕ, n % 2 = 1 → 772299 < n → n ≠ 772301 → Expressible n
theorem main : H1 → H2 → OMA.R_oeis_a360930_R1.H2 := by
  intro h1 h2 n hodd hb
  by_cases h : n = 772301
  · exact h1 n hodd hb h
  · exact h2 n hodd hb h
end OMA.R_oeis_a360930_R1_H2_R1

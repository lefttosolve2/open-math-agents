import OMAStatements.S_oeis_a331460
import Mathlib

/-!
Reduction of oeis-a331460: split reach-1 by residue of n mod 7
(divisible by 7 vs not).
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a331460_R1

open OMA.S_oeis_a331460

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n % 7 = 0 → ∃ k : ℕ, f^[k] n = 1

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n % 7 ≠ 0 → ∃ k : ℕ, f^[k] n = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331460.main := by
  intro h0 h1 n hn
  by_cases h : n % 7 = 0
  · exact h0 n hn h
  · exact h1 n hn h

end OMA.R_oeis_a331460_R1

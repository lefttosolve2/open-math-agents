import OMAStatements.S_oeis_a324037
import Mathlib

/-!
Reduction of oeis-a324037: split the three conjuncts of the modified
Collatz claim (fs reaches 1, f reaches 0, and a = b).
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a324037_R1

open OMA.S_oeis_a324037

def H1 : Prop := ∀ n : ℕ, ∃ k, fs^[k] (1 + 2 * n) = 1

def H2 : Prop := ∀ n : ℕ, ∃ k, f^[k] n = 0

def H3 : Prop := ∀ n : ℕ, a n = b n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a324037.main := by
  intro h1 h2 h3 n
  exact ⟨h1 n, h2 n, h3 n⟩

end OMA.R_oeis_a324037_R1

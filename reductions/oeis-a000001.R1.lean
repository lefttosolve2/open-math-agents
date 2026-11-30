import OMAStatements.S_oeis_a000001
import Mathlib

/-!
Reduction of oeis-a000001: split the two OEIS conjectures
(eventual 1s under gnu iteration, and gnu multiplicativity inequality).
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a000001_R1

open OMA.S_oeis_a000001

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, gnu^[k] n = 1

def H2 : Prop := ∀ i j : ℕ, gnu i * gnu j ≤ gnu (i * j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000001.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a000001_R1

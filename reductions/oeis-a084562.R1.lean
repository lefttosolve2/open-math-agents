import OMAStatements.S_oeis_a084562
import Mathlib

/-!
Reduction of oeis-a084562: split the ≤2 Goldbach-odd-prime partitions bound
by residue of n mod 4.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a084562_R1

open OMA.S_oeis_a084562

def H1 : Prop := ∀ n : ℕ, Even n → n % 4 = 0 → numPartitions n ≤ 2 → n ≤ 68

def H2 : Prop := ∀ n : ℕ, Even n → n % 4 = 2 → numPartitions n ≤ 2 → n ≤ 68

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084562.main := by
  intro h0 h2 n hn hpart
  have he : n % 2 = 0 := Nat.even_iff.mp hn
  have : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases this with h | h
  · exact h0 n hn h hpart
  · exact h2 n hn h hpart

end OMA.R_oeis_a084562_R1

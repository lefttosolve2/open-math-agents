import OMAStatements.S_oeis_a395160
import Mathlib

/-!
Reduction of oeis-a395160: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a395160_R1

open OMA.S_oeis_a395160

def H1 : Prop := ∀ n : ℕ, 0<n → Even n → blocks n=regionCount n ∧ ∀ k : ℕ, 1≤k → k≤blocks n → (∃ z : ℕ,row n k=(z:ℚ)) ∧
    row n k=((oddWeight n k:ℚ)+oddWeight n (regionCount n+1-k))/2 ∧
    row n k=symmetricPart n k/(scale n:ℚ) ∧
    row n k=symmetricPart n k*(∑ d∈oddDiv n,(d:ℚ))/(∑ d∈n.divisors,(d:ℚ)) ∧
    symmetricPart n k=∑ d∈(oddDiv n).filter (fun d => rank n d=k),((cells n d).card:ℚ)

def H2 : Prop := ∀ n : ℕ, 0<n → Odd n → blocks n=regionCount n ∧ ∀ k : ℕ, 1≤k → k≤blocks n → (∃ z : ℕ,row n k=(z:ℚ)) ∧
    row n k=((oddWeight n k:ℚ)+oddWeight n (regionCount n+1-k))/2 ∧
    row n k=symmetricPart n k/(scale n:ℚ) ∧
    row n k=symmetricPart n k*(∑ d∈oddDiv n,(d:ℚ))/(∑ d∈n.divisors,(d:ℚ)) ∧
    symmetricPart n k=∑ d∈(oddDiv n).filter (fun d => rank n d=k),((cells n d).card:ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395160.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a395160_R1

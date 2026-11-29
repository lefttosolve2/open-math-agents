import OMAStatements.S_oeis_a036766
import Mathlib

/-! # Reduction oeis-a036766.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a036766_R1

open OMA.S_oeis_a036766

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 100 → (-3*(3*(n : ℚ)+2)*(133*(n : ℚ)-347)*(3*(n : ℚ)+4)*((n : ℚ)+1)*a n + (111457*(n : ℚ)^4-364730*(n : ℚ)^3+228995*(n : ℚ)^2+19310*(n : ℚ)-33312)*a (n-1) + 5*(-68503*(n : ℚ)^4+346618*(n : ℚ)^3-590627*(n : ℚ)^2+397748*(n : ℚ)-90564)*a (n-2) - 25*((n : ℚ)-2)*(1933*(n : ℚ)^3-9435*(n : ℚ)^2+14354*(n : ℚ)-7518)*a (n-3) - 125*((n : ℚ)-2)*((n : ℚ)-3)*(1333*(n : ℚ)^2-4384*(n : ℚ)+2718)*a (n-4) - 625*(733*(n : ℚ)-400)*((n : ℚ)-2)*((n : ℚ)-3)*((n : ℚ)-4)*a (n-5) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 5 ≤ n → (-3*(3*(n : ℚ)+2)*(133*(n : ℚ)-347)*(3*(n : ℚ)+4)*((n : ℚ)+1)*a n + (111457*(n : ℚ)^4-364730*(n : ℚ)^3+228995*(n : ℚ)^2+19310*(n : ℚ)-33312)*a (n-1) + 5*(-68503*(n : ℚ)^4+346618*(n : ℚ)^3-590627*(n : ℚ)^2+397748*(n : ℚ)-90564)*a (n-2) - 25*((n : ℚ)-2)*(1933*(n : ℚ)^3-9435*(n : ℚ)^2+14354*(n : ℚ)-7518)*a (n-3) - 125*((n : ℚ)-2)*((n : ℚ)-3)*(1333*(n : ℚ)^2-4384*(n : ℚ)+2718)*a (n-4) - 625*(733*(n : ℚ)-400)*((n : ℚ)-2)*((n : ℚ)-3)*((n : ℚ)-4)*a (n-5) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a036766.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a036766_R1

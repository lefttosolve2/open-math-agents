import Mathlib

/-!
# A strictly weaker Hodge-number test for projectivity
Source: https://mathoverflow.net/questions/406665
Credit: @asternberg

Keep h²⁰=0 as one case. In dimension two also accept
h¹¹+8h¹⁰ < 10+10h²⁰. The difference is K² by Noether’s
formula. Riemann–Roch and Serre duality force quadratic growth
of one of the two signs of K along an unbounded subsequence.
The second test includes a smooth quintic surface, with h²⁰=4.
-/
namespace OMA.S_mo_406665
theorem main :
    (∀ q g h : ℤ, 12*(1-q+g)-(2-4*q+2*g+h)=10+10*g-8*q-h) ∧
    (∀ (c χ : ℝ) (u v : ℕ → ℝ), 0 < c →
      (∀ n : ℕ, χ + c*(n+1:ℝ)*n/2 ≤ u (n+1)+v n) →
      (∀ b : ℕ, ∃ n > b, c*(n:ℝ)^2/8 ≤ u n) ∨
      (∀ b : ℕ, ∃ n > b, c*(n:ℝ)^2/8 ≤ v n)) ∧
    ((45:ℕ)+8*0 < 10+10*4 ∧ (4:ℕ) ≠ 0) := by
  sorry
end OMA.S_mo_406665

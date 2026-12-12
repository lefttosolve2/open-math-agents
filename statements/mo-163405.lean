import Mathlib

/-!
# A uniform polynomial starting range for simultaneous squarefree almost primes

Source: https://mathoverflow.net/questions/163405 (112358)
Credit: @asternberg

The question allows a similar almost-prime result. We give a finite
lower estimate with all dependence on the coefficients visible. The
number of allowed prime factors grows with k. No optimization of the
Heath-Brown sieve weights is intended.

Use the standard preliminary progression avoiding primes ≤ k. Thus
the forms in the theorem are the positive linear functions of the new
variable after the substitution. The shifts, congruences, sieve limit,
block length and number of allowed factors may all vary. The condition
on cross products makes a common prime above y impossible. U bounds
the square root of every value in the block.

For example write B=k!. For admissible shifts |bᵢ|≤M, choose a residue
r modulo B avoiding all small primes and add a multiple of B to make
M ≤ r < M+B. Use Aᵢ=B and bᵢ+r as intercepts. Take a block length X,
D=2(E(k)+1), y=floor(X^(1/D)), R=2D and U=ceil(sqrt(2BX)).
It suffices to have y ≥ B(2M+B) and X sufficiently large in k. The
subtracted terms are o(X/log(X)^k), uniformly, giving a polynomial
threshold in M. The explicit finite product bound also permits using
a numerical cutoff without asymptotics.
-/

namespace OMA.S_mo_163405
open Finset Real
open scoped Classical
noncomputable section

def E (k : ℕ) := 4*(k+1)*(2*(50*(k+1)^2)+5)
def V (k y : ℕ) := ∏ p ∈ (Ioc k y).filter Nat.Prime, (1-(k:ℝ)/p)
variable {k : ℕ}
def val (A B : Fin k → ℕ) (i : Fin k) (t : ℕ) := A i*t+B i
def good (A B : Fin k → ℕ) (X R : ℕ) :=
  (Icc 1 X).filter fun t =>
    Squarefree (∏ i, val A B i t) ∧ ∀ i, (val A B i t).primeFactors.card ≤ R

def admissible (A B : Fin k → ℕ) (X y U R : ℕ) :=
  (∀ i, 0 < A i ∧ A i ≤ y) ∧
  (∀ i j, A i*B j ≤ y) ∧
  (∀ i j, i ≠ j → A i*B j ≠ A j*B i) ∧
  (∀ p : ℕ, p.Prime → p ≤ k → ∀ i t, ¬p ∣ val A B i t) ∧
  (∀ p : ℕ, p.Prime → k < p → ∀ i, p ∣ A i → ¬p ∣ B i) ∧
  (∀ i, val A B i X ≤ U^2 ∧ val A B i X ≤ y^R)

theorem main :
    ∀ k : ℕ, 0 < k → ∃ c : ℝ, 0 < c ∧
      ∀ y : ℕ, 2 ≤ y → k ≤ y →
        c / (log (y:ℝ))^k ≤ V k y ∧
        ∀ (A B : Fin k → ℕ) (X U R : ℕ), y ≤ U → admissible A B X y U R →
          (X:ℝ)/2 * V k y - (y:ℝ)^(E k) - k*((X:ℝ)/y + U) ≤
            ((good A B X R).card:ℝ) := by
  sorry

end
end OMA.S_mo_163405

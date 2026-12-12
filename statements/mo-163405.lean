import Mathlib

/-!
# A polynomial threshold for simultaneous squarefree almost primes

Source: https://mathoverflow.net/questions/163405 (112358)
Credit: @asternberg

For k nonproportional admissible integral linear forms with positive
leading coefficients and all coefficients bounded in absolute value by M,
the count up to x is at least c(k) x / (log x)^k once x is at least
C(k) (M+1)^(3(E(k)+4)). The product is squarefree and each factor has
at most E(k)+5 prime factors. The question explicitly allows analogous
results. These constants are not optimized. The special case of unit
slopes permits arbitrary distinct admissible shifts of either sign.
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

/-- The original affine forms, with arbitrary signed shifts. -/
def form (a : Fin k → ℕ) (b : Fin k → ℤ) (i : Fin k) (n : ℕ) : ℤ :=
  (a i : ℤ) * n + b i

/-- Count positive arguments up to x. All individual values must be positive.
The product is squarefree, so counting distinct prime factors here is the
same as counting prime factors with multiplicity. -/
def solutions (a : Fin k → ℕ) (b : Fin k → ℤ) (x R : ℕ) :=
  (Icc 1 x).filter fun n =>
    (∀ i, 0 < form a b i n) ∧
    Squarefree (∏ i, (form a b i n).toNat) ∧
    ∀ i, (form a b i n).toNat.primeFactors.card ≤ R

/-- A simultaneous local obstruction is forbidden at each prime. -/
def localCondition (a : Fin k → ℕ) (b : Fin k → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i, ¬ (p : ℤ) ∣ form a b i n

/-- The constants depend only on k. A polynomial of degree 3(E(k)+4)
in the height of the forms is a sufficient starting threshold. -/
theorem main : ∀ k : ℕ, 0 < k →
    ∃ C : ℕ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (M x : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ),
      (∀ i, 0 < a i ∧ a i ≤ M ∧ (b i).natAbs ≤ M) →
      (∀ i j, i ≠ j → (a i : ℤ) * b j ≠ (a j : ℤ) * b i) →
      localCondition a b → C * (M+1) ^ (3 * (E k + 4)) ≤ x →
      c * (x : ℝ) / (log (x : ℝ))^k ≤ (solutions a b x (E k + 5)).card := by
  sorry

end
end OMA.S_mo_163405

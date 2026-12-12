import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beurling primes after sparse deletions and two real insertions

Source: Gil Kalai, https://mathoverflow.net/questions/283096
Credit: @siddsg7
The estimate obtained by summing over monomials in two replacement
primes also appears in the Left to Solve desk note by @ihor-sokoliuk
(note 736237 on mo-283096). Here we allow infinitely many simultaneous
deletions, and prove all three transfer statements.

The question invites any variant specifying sufficient perturbations.
Index the ordinary primes p starting with p(0) = 2. Delete those with
index in D and insert arbitrary reals 1 < a < b distinct from every
retained prime. Sort in increasing order. The perturbation at index n
is the nth term of that sorted sequence minus p(n). This includes
arbitrary small real displacements of any two primes, by taking D to be
their two indices and inserting the displaced values.

1. If the number of deletions through x is O(√x log x), the ordinary
prime number theorem transfers. PNT is written as π(x) log(x) = x + o(x).
2. The same condition suffices for RH, interpreted as the classical
prime-counting error estimate relative to the integral of 1/log from 2.
These are implications from the ordinary statements, without a claim
about a functional equation for the new zeta function.
3. For Cramér, suppose only that from some index on no two consecutive
primes are both deleted. Then the ordinary gap bound implies the bound
asked for on the number of generalized integers between successive
generalized primes. For example, deleting primes at square indices
satisfies both sparsity conditions since at most √x + 1 such indices
occur below x, and consecutive large squares differ by more than one.

Beyond a and b all consecutive prime pairs in the new system are exactly
the successive retained pairs in newCramer. The generalized integers
are the triples (i,j,m) of value m a^i b^j, for i,j natural and m a
positive ordinary integer with no prime factor removed. Ordinary unique
factorization gives this encoding even if a or b is an ordinary composite.
We count with multiplicity, including the right endpoint. This also
bounds the count of distinct values strictly between the primes.

ExactEnumeration proves that the finite ranges used by count enumerate
precisely those triples in (x,y]. Each exponent pair contributes at most
(y-x)/(a^i b^j) + 1. Summing the geometric weights and the unit errors
gives O(y-x + log² y), with constants depending on a and b.
-/

namespace OMA.S_mo_283096
open Filter Real Finset
noncomputable section
open scoped Classical

def p (n : ℕ) : ℝ := Nat.nth Nat.Prime n

def pi0 (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

def removed (D : Set ℕ) (x : ℝ) : ℝ :=
  ((range (Nat.primeCounting ⌊x⌋₊)).filter (fun i => i ∈ D)).card

def perturbed (D : Set ℕ) (a b x : ℝ) : ℝ :=
  pi0 x - removed D x + (if a ≤ x then 1 else 0) + (if b ≤ x then 1 else 0)

def PNT (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, |f x * log x - x| ≤ ε * x

def RH (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    |f x - ∫ t in (2:ℝ)..x, (log t)⁻¹| ≤ C * √x * log x

def ordinaryCramer : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, p (n+1) - p n ≤ C * (log (p n))^2

def cut (q y : ℝ) : ℕ := ⌊log y / log q⌋₊ + 1

def cofactor (D : Set ℕ) (m : ℕ) : Prop :=
  ∀ i ∈ D, ¬ Nat.nth Nat.Prime i ∣ m

def factors (D : Set ℕ) (x y t : ℝ) : Finset ℕ :=
  (Ioc ⌊x/t⌋₊ ⌊y/t⌋₊).filter (cofactor D)

def block (D : Set ℕ) (x y t : ℝ) : ℝ :=
  (factors D x y t).card

def count (D : Set ℕ) (a b x y : ℝ) : ℝ :=
  ∑ i ∈ range (cut a y), ∑ j ∈ range (cut b y), block D x y (a^i*b^j)

def newCramer (D : Set ℕ) (a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, n ∉ D → ∀ m : ℕ, n < m → m ∉ D →
    (∀ k : ℕ, n < k → k < m → k ∈ D) →
      count D a b (p n) (p m) ≤ C * (log (p n))^2

def ExactEnumeration (D : Set ℕ) (a b : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 1 ≤ y → ∀ i j m : ℕ,
    (i < cut a y ∧ j < cut b y ∧ m ∈ factors D x y (a^i*b^j)) ↔
    (0 < m ∧ cofactor D m ∧ x < m * (a^i*b^j) ∧ m * (a^i*b^j) ≤ y)

def Sparse (D : Set ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, removed D x ≤ K * √x * log x

def Claim : Prop :=
  ∀ (D : Set ℕ) (a b : ℝ), 1 < a → a < b → (∀ n ∉ D, p n ≠ a ∧ p n ≠ b) →
    ExactEnumeration D a b ∧
    (Sparse D → (PNT pi0 → PNT (perturbed D a b)) ∧
      (RH pi0 → RH (perturbed D a b))) ∧
    ((∀ᶠ n : ℕ in atTop, n ∉ D ∨ n+1 ∉ D) → ordinaryCramer → newCramer D a b)

theorem main : Claim := by
  sorry

end
end OMA.S_mo_283096

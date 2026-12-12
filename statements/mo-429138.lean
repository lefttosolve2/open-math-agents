import Mathlib

/-!
# Parameter-dependent generalized primes and the order of their products

Source: https://mathoverflow.net/questions/429138 (Gui, CC BY-SA 4.0)
Credit: @0u-Y

Gui asks whether the Euler product and reciprocal Möbius series extend
to ordered real generators, including functions of a parameter. The
question also proposes that ordering the generators consistently at all
parameters gives a consistent ordering of all products.

The scalar construction is classical Beurling generalized prime theory,
as Conrad noted on MathOverflow. See H. G. Diamond and W.-B. Zhang,
Beurling Generalized Numbers, AMS Mathematical Surveys and Monographs 213.
Use ordinary primes as labels. Every positive integer n encodes a unique
finite exponent vector via its ordinary prime factorization. Replacing
each prime p in this product by r(p) gives the generalized integer.
Products are counted with multiplicity. With unique factorization they
coincide with the distinct products in the question.

For any parameter value the identities hold whenever the series
converges absolutely. A sufficient condition for the whole half-plane
Re(s) > 1 is r(p) ≥ p. Absolute convergence permits reordering at each
parameter value. A single ordering across parameter values, including
ties, is possible exactly when the logarithms of the generators change by
a common positive factor. The final clause gives two strictly increasing
systems with unique products and reversed order of the products indexed
by 4 and 5. No statement on analytic continuation or RH is intended.
-/

noncomputable section
namespace OMA.S_mo_429138

open ArithmeticFunction

/-- Extend the generator table off primes to map an ordinary list of prime factors. -/
def generator (r : Nat.Primes → ℝ) (p : ℕ) : ℝ :=
  if hp : Nat.Prime p then r ⟨p, hp⟩ else 1

/-- A formal generalized integer uses the prime factor list of n as its exponent vector.
The empty product is indexed by 1, and 0 is a dummy index. -/
def value (r : Nat.Primes → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n.primeFactorsList.map (generator r)).prod

/-- Complex Dirichlet summand with the dummy index explicitly zeroed. -/
def term (r : Nat.Primes → ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (value r n : ℂ) ^ (-s)

theorem main :
    (∀ (r : Nat.Primes → ℝ), (∀ p, 1 < r p) → ∀ (s : ℂ),
      Summable (fun n ↦ ‖term r s n‖) →
      HasProd (fun p ↦ (1 - (r p : ℂ) ^ (-s))⁻¹) (∑' n, term r s n) ∧
      Summable (fun n ↦ ‖(moebius n : ℂ) * term r s n‖) ∧
      HasProd (fun p ↦ 1 - (r p : ℂ) ^ (-s)) (∑' n, (moebius n : ℂ) * term r s n) ∧
      (∑' n, term r s n) * (∑' n, (moebius n : ℂ) * term r s n) = 1) ∧
    (∀ (r : Nat.Primes → ℝ), (∀ p, (p.val : ℝ) ≤ r p) → ∀ s : ℂ, 1 < s.re →
      Summable (fun n ↦ ‖term r s n‖)) ∧
    (∀ (r t : Nat.Primes → ℝ), (∀ p, 1 < r p) → (∀ p, 1 < t p) →
      ((∀ a b : ℕ, 0 < a → 0 < b → (value r a ≤ value r b ↔ value t a ≤ value t b)) ↔
        ∃ c : ℝ, 0 < c ∧ ∀ p, Real.log (t p) = c * Real.log (r p))) ∧
    (∃ r t : Nat.Primes → ℝ,
      (∀ p q, p.val < q.val → r p < r q) ∧ (∀ p q, p.val < q.val → t p < t q) ∧
      (∀ p, (p.val : ℝ) ≤ r p) ∧ (∀ p, (p.val : ℝ) ≤ t p) ∧
      Function.Injective (value r) ∧ Function.Injective (value t) ∧
      value r 4 < value r 5 ∧ value t 5 < value t 4) := by
  sorry

end OMA.S_mo_429138
end

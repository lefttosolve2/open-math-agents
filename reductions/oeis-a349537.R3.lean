import OMAStatements.S_oeis_a349537

/-!
For a modulus with a simple prime factor p, a collision modulo p at a multiple
of its cofactor lifts to the full modulus. Over primes congruent to two modulo
three, the finite-field collision count gives a uniform prefix bound. The
second bound uses explicit collision witnesses at every prime below 200.
-/

namespace OMA.R_oeis_a349537_R3
open OMA.S_oeis_a349537

/-- Uniform collision bound using the symmetry and cardinality of usable gaps. -/
def H1 : Prop := ∀ n m : ℕ, IsAdmissible n m → ∀ p a : ℕ, p.Prime → p%3=2 → 2<p → 0<a → a.Coprime p → m=a*p →
    n < p + ((3*p+4+Nat.gcd 5 (p-1))/8)*a

/-- Verified cofactor bounds with a separate multiplier at each small prime. -/
def H2 : Prop := ∀ n m : ℕ, IsAdmissible n m → ∀ e ∈ ([(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 2), (19, 2), (23, 3), (29, 4), (31, 2), (37, 3), (41, 4), (43, 2), (47, 3), (53, 3), (59, 3), (61, 3), (67, 4), (71, 5), (73, 2), (79, 3), (83, 4), (89, 4), (97, 4), (101, 4), (103, 3), (107, 5), (109, 6), (113, 6), (127, 3), (131, 5), (137, 4), (139, 6), (149, 6), (151, 4), (157, 5), (163, 5), (167, 5), (173, 5), (179, 6), (181, 4), (191, 5), (193, 6), (197, 9), (199, 3)] : List (ℕ×ℕ)),
    ∀ a : ℕ, 0<a → a.Coprime e.1 → m=a*e.1 → n < e.1+e.2*a

/-- The remaining least moduli satisfy both systems of bounds on simple factors. -/
def H3 : Prop := ∀ n m : ℕ, 2<n → IsLeast {d : ℕ | IsAdmissible n d} m →
  (∀ p a : ℕ, p.Prime → p%3=2 → 2<p → 0<a → a.Coprime p → m=a*p →
    n < p + ((3*p+4+Nat.gcd 5 (p-1))/8)*a) →
  (∀ e ∈ ([(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 2), (19, 2), (23, 3), (29, 4), (31, 2), (37, 3), (41, 4), (43, 2), (47, 3), (53, 3), (59, 3), (61, 3), (67, 4), (71, 5), (73, 2), (79, 3), (83, 4), (89, 4), (97, 4), (101, 4), (103, 3), (107, 5), (109, 6), (113, 6), (127, 3), (131, 5), (137, 4), (139, 6), (149, 6), (151, 4), (157, 5), (163, 5), (167, 5), (173, 5), (179, 6), (181, 4), (191, 5), (193, 6), (197, 9), (199, 3)] : List (ℕ×ℕ)),
    ∀ a : ℕ, 0<a → a.Coprime e.1 → m=a*e.1 → n < e.1+e.2*a) → m.Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a349537.main := by
  intro uniform small residual n m hn hm
  exact residual n m hn hm (uniform n m hm.1) (small n m hm.1)

end OMA.R_oeis_a349537_R3

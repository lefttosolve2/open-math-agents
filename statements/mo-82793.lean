import Mathlib

/-!
# Collapse of a modular-esque polynomial recurrence

Source: https://mathoverflow.net/questions/82793
Credit: @zarnab222-dev

The question considers f_n = a f_{n-1} + b f_{n-2} for n = 1 mod k, f_n = f_{n-1} + a b f_{n-2}
for n = 2 mod k, and f_n = f_{n-1} + b f_{n-2} otherwise, and says: My preliminary work suggests
that for all k, it should collapse down into a single second-order recurrence relation
f_{n,k} = a_k(x) f_{n-k,k} + b_k(x) f_{n-2k,k}, the same a_k, b_k for every residue class.
Stated here: for every k >= 3 (so that the residues 1, 2 and the others are distinct cases) and
all a, b in any commutative ring (for instance polynomials a(x), b(x)), there are A, B such that
every sequence obeying the recurrence for n >= 2 satisfies f n = A f (n-k) + B f (n-2k) for all
n > 2k. The recurrence is used from n = 2 on, with f 0 and f 1 free initial values.
-/

namespace OMA.S_mo_82793

/-- The coefficients `(c, d)` of `f n = c * f (n - 1) + d * f (n - 2)` at step `n`. -/
def coef {R : Type} [CommRing R] (k n : ℕ) (a b : R) : R × R :=
  if n % k = 1 then (a, b) else if n % k = 2 then (1, a * b) else (1, b)

theorem main : ∀ k : ℕ, 3 ≤ k → ∀ (R : Type) [CommRing R] (a b : R), ∃ A B : R,
    ∀ f : ℕ → R,
      (∀ n, 2 ≤ n → f n = (coef k n a b).1 * f (n - 1) + (coef k n a b).2 * f (n - 2)) →
        ∀ n, 2 * k < n → f n = A * f (n - k) + B * f (n - 2 * k) := by
  sorry

end OMA.S_mo_82793

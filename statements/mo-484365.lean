import Mathlib

/-!
# When is the socle of an artinian local ring the top power of its maximal ideal?
Source: https://mathoverflow.net/questions/484365

Let (R, m) be artinian local with m^(n+1) = 0.  Always m^n is contained in the socle (0 : m);
the asker wants to know when equality holds.  We settle it for the basic family of all
truncated polynomial rings R = k[x_1,...,x_d] / (x_1,...,x_d)^(n+1) (k a field, d >= 1):
R is local with maximal ideal m = the image of (x_1,...,x_d) (the unique maximal ideal),
m^(n+1) = 0, m^n is nonzero (so n is the exact nilpotency index), and the socle
(0 : m) = {x | x * y = 0 for all y in m} equals m^n exactly.
-/

namespace OMA.S_mo_484365

/-- The truncated polynomial ring `k[x_1..x_d] / (x_1..x_d)^(n+1)`. -/
abbrev TR (k : Type) [Field k] (d n : ℕ) : Type :=
  MvPolynomial (Fin d) k ⧸
    ((Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k))) ^ (n + 1))

/-- The image of the ideal `(x_1..x_d)` in `TR k d n`. -/
noncomputable abbrev TM (k : Type) [Field k] (d n : ℕ) : Ideal (TR k d n) :=
  Ideal.map (Ideal.Quotient.mk
    ((Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k))) ^ (n + 1)))
    (Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k)))

theorem main : ∀ (k : Type) [Field k] (d n : ℕ), 0 < d →
    ((TM k d n).IsMaximal ∧ ∀ J : Ideal (TR k d n), J.IsMaximal → J = TM k d n) ∧
    (TM k d n) ^ (n + 1) = ⊥ ∧
    (TM k d n) ^ n ≠ ⊥ ∧
    {x : TR k d n | ∀ y ∈ TM k d n, x * y = 0} = ((TM k d n) ^ n : Ideal (TR k d n)) := by
  sorry

end OMA.S_mo_484365

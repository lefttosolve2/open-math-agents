import Mathlib

/-!
# Frobenius on supersingular p-torsion over a ramified local field

Source: https://mathoverflow.net/questions/507058 (CO2)
Credit: @asternberg

Use arithmetic Frobenius (residue power q=p^f), choosing a lift fixing
the prime-to-p uniformizer radicals. Its invariant meaning is a coset
modulo inertia. In the formal parameter scaled at a Newton slope it
acts on leading residues by x ↦ x^q. No restriction on absolute
ramification is needed.

One slope gives a plane of roots x^(p²)=A x+B x^p, including the
collinear case. The recurrence computes Frobenius on a basis without
factoring the full division field, and detects scalar Frobenius.

Two slopes give two lines, each cut out by x^p=c x (on the outer
edge first take p-th roots). The q-power ratios give the diagonal.
In the filtration basis T is upper triangular. Nontrivial wild image
fills the entire upper-right entry by left multiplication. Otherwise
tame inertia is diagonalizable and Frobenius commutes with it. The
p(p−1) and p−1 powers are the tests over the corresponding unramified
extensions after adjoining a (p−1)-st root of a uniformizer. The former
detects wild inertia by failure of full rationality, the latter resolves
the possible Jordan ambiguity. See the PR for the local-field translation.
-/

namespace OMA.S_mo_507058

def coeffs {K : Type} [Field K] (p : ℕ) (A B : K) : ℕ → K × K
  | 0 => (1,0)
  | n+1 =>
    let z := coeffs p A B n
    (A*z.2^p, z.1^p + B*z.2^p)

def T {K : Type} [Field K] (a b d : K) : Matrix (Fin 2) (Fin 2) K :=
  !![a,b;0,d]

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (∀ (K : Type) [Field K] [CharP K p] (A B : K) (f : ℕ),
      let z := coeffs p A B f
      let plane := fun x : K => (x^p)^p = A*x + B*x^p
      (∀ x, plane x → x^(p^f) = z.1*x + z.2*x^p) ∧
      (∀ x y, plane x → plane y → x*y^p ≠ y*x^p →
        ((∃ lam : K, x^(p^f) = lam*x ∧ y^(p^f) = lam*y) ↔ z.2 = 0)) ∧
      (∀ c x : K, c^(p^f) = c → x^p = c*x → (x^(p^f)/x)^p = x^(p^f)/x)) ∧
    ∀ a b d : ZMod p, a ≠ 0 → d ≠ 0 →
      (T a b d)^(p*(p-1)) = 1 ∧
      ((T a b d)^(p-1) = 1 ↔ a ≠ d ∨ b = 0) ∧
      (∀ c, ∃ u, T 1 u 1 * T a b d = T a c d) ∧
      (a ≠ d → ∃ u, T a b d * T 1 u 1 = T 1 u 1 * T a 0 d) ∧
      (∀ r s, r ≠ s → T r 0 s * T a b d = T a b d * T r 0 s → b = 0) ∧
      (a = d → b ≠ 0 → T a b d * T b 0 1 = T b 0 1 * T a 1 a) := by
  sorry

end OMA.S_mo_507058

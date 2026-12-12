import Mathlib

/-!
# The tensor-square localization kernel contains independent determinant classes

Source: https://mathoverflow.net/questions/476688 (kindasorta)
Credit: @asternberg

Negative answer to the proposed triviality, even after finite extension.
Keep exactly the local condition in the question. Take n+1 primes
other than p in S. In an integral basis of TₚE, tensors are 2 × 2
matrices and the action is X ↦ ρ(g) X ρ(g)ᵀ. The determinant is the
cyclotomic character. Use the Kummer cocycles b and cᵢ of these primes,
in a compatible basis of roots of unity. At p all are units, so their
classes are multiples r and sᵢ of a single unit class z for odd p,
with r nonzero. At the ith other prime choose a generator of the
p-part of tame inertia. Its determinant is 1 and its Kummer coordinates
are 0 for b and the ith unit vector for the c's.

The statement uses these explicit cocycle formulas over any
characteristic-zero domain, in particular ℤ_p. It constructs n
independent elements in the kernel and proves their independence
modulo coboundaries on every finite-index subgroup. The functions
are explicit to retain continuity for the profinite application.
-/

namespace OMA.S_mo_476688

open Matrix

abbrev T (R : Type) := Matrix (Fin 2) (Fin 2) R
def alt {R : Type} [CommRing R] (x : R) : T R := !![0,x;-x,0]

def tensorAction {R : Type} [CommRing R] (g X : T R) : T R := g * X * gᵀ

def combo {G R : Type} [CommRing R] (b c : G → R) (r s : R) (g : G) : T R :=
  alt (r*c g - s*b g)

theorem main : ∀ (R G L : Type) [CommRing R] [IsDomain R] [CharZero R]
    [Group G] [Group L] (ρ : G →* T R) (loc : L →* G) (n : ℕ)
    (b : G → R) (c : Fin n → G → R) (r : R) (s : Fin n → R)
    (z : L → R) (u : R) (w : Fin n → R) (τ : Fin n → G),
    r ≠ 0 →
    (∀ g h, b (g*h) = b g + (ρ g).det * b h) →
    (∀ i g h, c i (g*h) = c i g + (ρ g).det * c i h) →
    (∀ x, b (loc x) = r*z x + ((ρ (loc x)).det-1)*u) →
    (∀ i x, c i (loc x) = s i*z x + ((ρ (loc x)).det-1)*w i) →
    (∀ j, (ρ (τ j)).det = 1 ∧ b (τ j) = 0 ∧
      ∀ i, c i (τ j) = if i = j then 1 else 0) →
    let f := fun i => combo b (c i) r (s i)
    (∀ i g h, f i (g*h) = f i g + tensorAction (ρ g) (f i h)) ∧
    (∀ i, ∃ X, ∀ x, f i (loc x) = tensorAction (ρ (loc x)) X - X) ∧
    (∀ (H : Subgroup G), H.index ≠ 0 → ∀ a : Fin n → R,
       (∃ X, ∀ g ∈ H, (∑ i, a i • f i g) = tensorAction (ρ g) X - X) →
       ∀ i, a i = 0) := by
  sorry

end OMA.S_mo_476688

import Mathlib

/-!
# Descent and construction for products of supersingular elliptic curves

Source: https://mathoverflow.net/questions/300406 (Dimitri Koshelev)
Credit: @asternberg

Over 𝔽_(p²), p odd, write u = Frob_(p²)/p on each curve. The test is
that either all four u are the same central sign, or the two unordered
pairs of elliptic isomorphism classes already coincide over the field.

Here is the normal form of the test. Label each factor by its normalized
trace t and a field element. For central t = ±2 this element is j. For
other t it is the derivative of u. Between different traces all maps
vanish. For a trace occurring once, an isomorphism on that block is
one of curves. For repeated noncentral trace, the tangent map intertwines
the two normalized automorphisms. The first clause decodes the resulting
matrix test. The second handles the exceptional geometric automorphisms
in characteristic 3. On y²=x³−x they are (x,y) ↦ (a²x+r,a³y), with
a a fourth root of unity (encoded by i mod 4), r in 𝔽₃.

The construction for the repeated central sign uses two cyclic isogenies
of the same degree n prime to p. The maps u,h are dual and k is the
second isogeny. Lift the torsion matching so v h w + k vanishes on
n-torsion and divide by n to obtain z. The last clause verifies the
resulting block isomorphism on geometric points. The isogenies in
this calculation are separable, and descent is automatic for a common
scalar Frobenius. The PR gives the geometric details and algorithm.
-/

namespace OMA.S_mo_300406

open Matrix

def central (t : ℤ) : Prop := t = 2 ∨ t = -2

def criterion {K : Type} (a b : Fin 2 → ℤ) (x y : Fin 2 → K) : Prop :=
  (central (a 0) ∧ a 0 = a 1 ∧ a 0 = b 0 ∧ a 0 = b 1) ∨
  ∃ σ : Equiv.Perm (Fin 2), ∀ i, a i = b (σ i) ∧ x i = y (σ i)

def test {K : Type} [Field K] (a b : Fin 2 → ℤ) (x y : Fin 2 → K) : Prop :=
  ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧
    ∀ i j, M j i ≠ 0 → a i = b j ∧
      (central (a i) ∧ a 0 = a 1 ∨ M j i * x i = y j * M j i)

abbrev Aut3 := ZMod 4 × ZMod 3
def sign3 (i : ZMod 4) : ZMod 3 := (-1)^i.val
def compose3 (s t : Aut3) : Aut3 := (s.1+t.1, s.2+sign3 s.1*t.2)
def central3 (s : Aut3) : Prop := s.1.val % 2 = 0 ∧ s.2 = 0

def size {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (h : A →+ B) (n : ℕ) : Prop :=
  Function.Surjective h ∧ Finite h.ker ∧ Nat.card h.ker = n

theorem main :
    (∀ (K : Type) [Field K] (a b : Fin 2 → ℤ) (x y : Fin 2 → K),
      test a b x y ↔ criterion a b x y) ∧
    (∀ s t : Aut3, ¬central3 s → ¬central3 t →
      ((∃ h, compose3 h s = compose3 t h) ↔ s.1 = t.1)) ∧
    ∀ (A B C D : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
      (n : ℕ) (u : A →+ C) (h : C →+ A) (k : B →+ D)
      (v : A →+ D) (w : B →+ C) (z : B →+ D),
      size h n → size k n →
      size (nsmulAddMonoidHom (α:=B) n) (n^2) →
      size (nsmulAddMonoidHom (α:=C) n) (n^2) →
      (∀ c, u (h c) = n • c) →
      (∀ b, n • z b = v (h (w b)) + k b) →
      Function.Bijective (fun t : A × B => (u t.1 + w t.2, v t.1 + z t.2)) := by
  sorry

end OMA.S_mo_300406

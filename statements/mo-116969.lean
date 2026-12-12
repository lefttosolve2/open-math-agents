import Mathlib

/-!
# Local descent over an algebraically closed constant field

Source: https://mathoverflow.net/questions/116969 (pedro)
Credit: @asternberg

Use the procyclic tame presentation. In degree zero take fixed points
of a tame generator s on G = E[p]. In degree one take representatives
y in G modulo s−1. The Weil pairing e is written as an isomorphism to
the complex character group by choosing compatible roots of unity.

The higher levels T n = E[p^(n+1)] have inclusion u of E[p] and projection
r by p^n. The Kummer image consists exactly of classes becoming
coboundaries at some level. Indeed a local point can be taken p-primary
torsion modulo p, since the identity component is p-divisible and the
component group is finite. Conversely a division point witnessing a
coboundary gives a fixed point after multiplication by p.

The duality is between degrees zero and one. We give the annihilator
description at *all* levels, hence for the whole Kummer image. The
same-degree cup product is zero (p-cohomological dimension one),
so self-orthogonality with equality for that product would require
the whole group. The last clause gives the good reduction obstruction
with trivial tame action. The argument needs no reduction-type split.
-/

namespace OMA.S_mo_116969

def boundary {G : Type} [AddCommGroup G] (s : G ≃+ G) (y : G) : Prop :=
  ∃ x, s x - x = y

def fixedImage {G T : Type} [AddCommGroup G] [AddCommGroup T]
    (t : T ≃+ T) (r : T →+ G) : Set G := {x | ∃ a, t a = a ∧ r a = x}

theorem main : ∀ (G : Type) [AddCommGroup G] [Finite G]
    (s : G ≃+ G) (e : G ≃+ AddChar G ℂ)
    (inv : ∀ x y, e (s x) (s y) = e x y),
    (∀ χ : AddChar G ℂ, (∀ x, χ (s x) = χ x) ↔
      ∃! a, s a = a ∧ e a = χ) ∧
    (∀ y, boundary s y ↔ ∀ x, s x = x → e x y = 1) ∧
    ∀ (T : ℕ → Type) [∀ n, AddCommGroup (T n)] [∀ n, Finite (T n)]
      (t : ∀ n, T n ≃+ T n) (w : ∀ n, T n ≃+ AddChar (T n) ℂ)
      (u : ∀ n, G →+ T n) (r : ∀ n, T n →+ G),
      (∀ n x y, w n (t n x) (t n y) = w n x y) →
      (∀ n x y, w n x (u n y) = e (r n x) y) →
      Antitone (fun n => fixedImage (t n) (r n)) →
      let U := ⋂ n, fixedImage (t n) (r n)
      let K := fun y => ∃ n, boundary (t n) (u n y)
      (∀ n y, boundary (t n) (u n y) ↔
        ∀ x ∈ fixedImage (t n) (r n), e x y = 1) ∧
      (∀ y, K y ↔ ∀ x ∈ U, e x y = 1) ∧
      ((∀ y, K y) ↔ ∀ x ∈ U, x = 0) ∧
      ((∀ x, s x = x) → (∀ n x, t n x = x) → (∀ n, Function.Injective (u n)) →
        ∀ y, y ≠ 0 → ¬ K y ∧ ¬ boundary s y) := by
  sorry

end OMA.S_mo_116969

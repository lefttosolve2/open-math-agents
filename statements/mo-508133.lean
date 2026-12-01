import Mathlib

/-! # Equivariant coherent reflexive sheaves and the affine quotient
Source: https://mathoverflow.net/questions/508133

Affine module formulation for the order-two reductive group acting by reflection
on the complex affine line. The two underlying modules are free of rank one.
An equivalence with sheaves on the affine invariant-ring quotient would reflect
isomorphisms on these modules. -/
namespace OMA.S_mo_508133

abbrev A := Polynomial ℂ
noncomputable def σ (p : A) : A := p.comp (-Polynomial.X)
def fixed (ε : ℂ) := {p : A // σ p = Polynomial.C ε * p}

theorem main :
    ∀ f : A →ₗ[A] A, (∀ p, σ (f p) = -(f (σ p))) →
      (∀ h : ∀ p : fixed 1, σ (f p.val) = Polynomial.C (-1) * f p.val,
        Function.Bijective (fun p : fixed 1 => (⟨f p.val, h p⟩ : fixed (-1))) →
          Function.Bijective f) := by sorry

end OMA.S_mo_508133

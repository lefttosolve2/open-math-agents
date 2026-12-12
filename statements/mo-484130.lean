import Mathlib

/-!
# Connectedness of equivariant Hilbert schemes of points of affine spaces (or as orbifolds)?

Source: https://mathoverflow.net/questions/484130

For `n ≥ 3`, let `G = ℤ/(n + 1)ℤ` act on `ℂⁿ` in `Aₙ`-type via
`ζ · (x₁, ..., xₙ) = (ζ x₁, ζ⁻¹ x₂, x₃, ..., xₙ)`, where `ζ` is a primitive `(n + 1)`-th root of
unity, and let `R` be a finite-dimensional complex representation of `G`. Is the equivariant
Hilbert scheme of points `Hilb^R([ℂⁿ / (ℤ/(n + 1)ℤ)]) = Hilb^R(ℂⁿ)^G` — parameterizing
`G`-invariant ideals `I ⊆ ℂ[x₁, ..., xₙ]` whose quotient `ℂ[x₁, ..., xₙ] / I` is `G`-equivariantly
isomorphic to `R`, endowed with the Zariski topology from its closed Grassmannian–Plücker
embedding —
connected (whenever nonempty)?
-/

namespace OMA.S_mo_484130

/-- The eigenvalue by which `g ∈ ℤ/(n + 1)ℤ` scales the `i`-th coordinate under the `Aₙ`-type
action `ζ · (x₁, x₂, x₃, ..., xₙ) = (ζ x₁, ζ⁻¹ x₂, x₃, ..., xₙ)`. -/
noncomputable def anCoordScale (n : ℕ) (ζ : ℂ) (g : ZMod (n + 1)) (i : Fin n) : ℂ :=
  if i.val = 0 then ζ ^ g.val
  else if i.val = 1 then (ζ ^ g.val)⁻¹
  else 1

/-- Induced `ℂ`-algebra action of `g ∈ ℤ/(n + 1)ℤ` on `ℂ[x₁, ..., xₙ]`. -/
noncomputable def anPolyAction (n : ℕ) (ζ : ℂ) (g : ZMod (n + 1)) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval fun i =>
    MvPolynomial.C (anCoordScale n ζ g i) * MvPolynomial.X i

/-- An ideal `I ⊆ ℂ[x₁, ..., xₙ]` is `G`-invariant under the `Aₙ`-type `ℤ/(n + 1)ℤ`-action. -/
def IsAnInvariantIdeal (n : ℕ) (ζ : ℂ) (I : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ (g : ZMod (n + 1)) (f : MvPolynomial (Fin n) ℂ), f ∈ I → anPolyAction n ζ g f ∈ I

/-- The quotient `ℂ[x₁, ..., xₙ] / I` is `ℤ/(n + 1)ℤ`-equivariantly isomorphic to the complex
representation `(V, ρ)`. -/
def HasQuotientRep (n : ℕ) (ζ : ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Multiplicative (ZMod (n + 1))) V)
    (I : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∃ e : (MvPolynomial (Fin n) ℂ ⧸ I) ≃ₗ[ℂ] V,
    ∀ (g : ZMod (n + 1)) (f : MvPolynomial (Fin n) ℂ),
      e (Ideal.Quotient.mk I (anPolyAction n ζ g f)) =
        ρ (Multiplicative.ofAdd g) (e (Ideal.Quotient.mk I f))

/-- Closed points of the equivariant Hilbert scheme `Hilb^R(ℂⁿ)^G = Hilb^R([ℂⁿ / (ℤ/(n + 1)ℤ)])`. -/
def EquivHilb (n : ℕ) (ζ : ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Multiplicative (ZMod (n + 1))) V) : Type :=
  {I : Ideal (MvPolynomial (Fin n) ℂ) // IsAnInvariantIdeal n ζ I ∧ HasQuotientRep n ζ ρ I}

/-- Multi-indices in `ℕⁿ` of total degree at most `D`, indexing the monomial basis of
`ℂ[x₁, ..., xₙ]_{≤ D}`. -/
abbrev BoundedMonom (n D : ℕ) : Type :=
  {α : Fin n → Fin (D + 1) // ∑ i : Fin n, (α i).val ≤ D}

/-- Linear inclusion of `ℂ[x₁, ..., xₙ]_{≤ D}` into `ℂ[x₁, ..., xₙ]` in the monomial basis. -/
noncomputable def boundedPolyEval (n D : ℕ) :
    (BoundedMonom n D → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  ∑ α : BoundedMonom n D,
    (LinearMap.proj α).smulRight
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (α.1 i).val) (1 : ℂ))

/-- The degree-`≤ D` truncation `I ∩ ℂ[x₁, ..., xₙ]_{≤ D}` of an ideal `I ⊆ ℂ[x₁, ..., xₙ]`
in monomial coordinates. -/
noncomputable def truncIdealSubspace (n D : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) :
    Submodule ℂ (BoundedMonom n D → ℂ) :=
  (I.restrictScalars ℂ).comap (boundedPolyEval n D)

/-- Plücker coordinates of a `d`-dimensional quotient `π : ℂ[x₁, ..., xₙ]_{≤ D} ↠ ℂᵈ`. -/
noncomputable def pluckerCoords {n D d : ℕ}
    (π : (BoundedMonom n D → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (s : Fin d → BoundedMonom n D) : ℂ :=
  Matrix.det fun a b : Fin d => π (Pi.single (s a) (1 : ℂ)) b

/-- Principal Zariski-open subset `D₊(F)` on `Hilb^R(ℂⁿ)^G` pulled back from the projective
Plücker embedding into `Gr^d(ℂ[x₁, ..., xₙ]_{≤ d + 1}) ↪ ℙ(⋀ᵈ (ℂ[x₁, ..., xₙ]_{≤ d + 1})*)`,
where `d = dim_ℂ R` and `F` is a homogeneous polynomial in the Plücker coordinates. -/
def pluckerBasicOpen (n : ℕ) (ζ : ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Multiplicative (ZMod (n + 1))) V)
    (F : MvPolynomial (Fin (Module.finrank ℂ V) →
      BoundedMonom n (Module.finrank ℂ V + 1)) ℂ) :
    Set (EquivHilb n ζ ρ) :=
  {I | ∃ π : (BoundedMonom n (Module.finrank ℂ V + 1) → ℂ) →ₗ[ℂ]
        (Fin (Module.finrank ℂ V) → ℂ),
      Function.Surjective π ∧
      LinearMap.ker π = truncIdealSubspace n (Module.finrank ℂ V + 1) I.1 ∧
      MvPolynomial.eval (pluckerCoords π) F ≠ 0}

/-- The Zariski topology on the equivariant Hilbert scheme `Hilb^R(ℂⁿ)^G`, induced by its
closed Grassmannian–Plücker embedding into `Gr^d(ℂ[x₁, ..., xₙ]_{≤ d + 1})`. -/
instance equivHilbZariskiTopology (n : ℕ) (ζ : ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Multiplicative (ZMod (n + 1))) V) :
    TopologicalSpace (EquivHilb n ζ ρ) :=
  TopologicalSpace.generateFrom
    {U | ∃ (k : ℕ) (F : MvPolynomial (Fin (Module.finrank ℂ V) →
          BoundedMonom n (Module.finrank ℂ V + 1)) ℂ),
        F.IsHomogeneous k ∧ U = pluckerBasicOpen n ζ ρ F}

theorem main :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ (ζ : ℂ), IsPrimitiveRoot ζ (n + 1) →
        ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
          (ρ : Representation ℂ (Multiplicative (ZMod (n + 1))) V),
          Nonempty (EquivHilb n ζ ρ) → ConnectedSpace (EquivHilb n ζ ρ) := by
  sorry

end OMA.S_mo_484130

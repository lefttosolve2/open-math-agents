import Mathlib

/-!
# Components of a fiber product under a tangent-space condition

https://mathoverflow.net/questions/177983

The proposed sufficient condition on the sum of the differentials, for smooth
irreducible affine spaces over the algebraically closed field ℂ. The fiber product
is described on its closed points in the Zariski topology. Dominance, irreducible
components, and the tangent map on affine spaces are expressed respectively by
Zariski density, maximal irreducible subsets, and the polynomial Jacobian.
-/

namespace OMA.S_mo_177983

open MvPolynomial

noncomputable section

abbrev PolynomialMap (m n : ℕ) := Fin n → MvPolynomial (Fin m) ℂ

def value {m n : ℕ} (f : PolynomialMap m n) (x : Fin m → ℂ) : Fin n → ℂ :=
  fun i => eval x (f i)

def differential {m n : ℕ} (f : PolynomialMap m n) (x v : Fin m → ℂ) : Fin n → ℂ :=
  fun i => ∑ j, eval x (pderiv j (f i)) * v j

abbrev zariski (ι : Type) : TopologicalSpace (ι → ℂ) :=
  TopologicalSpace.induced (pointToPoint (k := ℂ)) inferInstance

def PolyFiberProduct {m n r : ℕ} (f : PolynomialMap m r) (g : PolynomialMap n r) :=
  {p : Fin m ⊕ Fin n → ℂ // value f (p ∘ Sum.inl) = value g (p ∘ Sum.inr)}

abbrev fiberTopology {m n r : ℕ} (f : PolynomialMap m r) (g : PolynomialMap n r) :
    TopologicalSpace (PolyFiberProduct f g) :=
  TopologicalSpace.induced Subtype.val (zariski (Fin m ⊕ Fin n))

def projection {m n r : ℕ} {f : PolynomialMap m r} {g : PolynomialMap n r}
    (p : PolyFiberProduct f g) : Fin r → ℂ :=
  value f (p.val ∘ Sum.inl)

theorem main : ∀ {m n r : ℕ} (f : PolynomialMap m r) (g : PolynomialMap n r)
    (p : PolyFiberProduct f g),
    @DenseRange (Fin r → ℂ) (zariski (Fin r)) (Fin m → ℂ) (value f) →
    @DenseRange (Fin r → ℂ) (zariski (Fin r)) (Fin n → ℂ) (value g) →
    Function.Surjective (fun v : (Fin m → ℂ) × (Fin n → ℂ) =>
      differential f (p.val ∘ Sum.inl) v.1 + differential g (p.val ∘ Sum.inr) v.2) →
    ∃ C ∈ @irreducibleComponents (PolyFiberProduct f g) (fiberTopology f g),
      p ∈ C ∧ @Dense _ (zariski (Fin r)) (projection '' C) := by
  sorry

end

end OMA.S_mo_177983

import Mathlib

/-!
# Faces of polyhedral cones and open immersions of affine toric schemes

Source: https://mathoverflow.net/questions/306280
Credit: @kent234535

Let `V` be a finite-dimensional `ℝ`-vector space, `N` a `ℤ`-structure on `V`, and `M` its dual
`ℤ`-structure on `V^*`. Given `N`-rational pointed (strictly convex) polyhedral cones
`τ ⊆ σ ⊆ V` and a nonzero commutative ring `R`, the inclusion `σ^∨ ∩ M ⊆ τ^∨ ∩ M` induces a
morphism of affine toric schemes `h_{τ,σ}(R) : Spec R[τ^∨_M] ⟶ Spec R[σ^∨_M]`.
If `h_{τ,σ}(R)` is an open immersion for some nonzero ring `R`, then `τ` is a face of `σ`.
-/

namespace OMA.S_mo_306280

open AlgebraicGeometry

def IsZStructure {V : Type} [AddCommGroup V] [Module ℝ V] (N : Submodule ℤ V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℝ V), N = Submodule.span ℤ (Set.range b)

def dualZStructure {V : Type} [AddCommGroup V] [Module ℝ V] (N : Submodule ℤ V) :
    Submodule ℤ (Module.Dual ℝ V) where
  carrier := {f : Module.Dual ℝ V | ∀ n ∈ N, ∃ z : ℤ, f n = (z : ℝ)}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' hf hg n hn := by
    obtain ⟨a, ha⟩ := hf n hn
    obtain ⟨b, hb⟩ := hg n hn
    exact ⟨a + b, by simp [ha, hb]⟩
  smul_mem' c f hf n hn := by
    obtain ⟨a, ha⟩ := hf n hn
    exact ⟨c * a, by simp [ha]⟩

def IsNRationalPolyhedral {V : Type} [AddCommGroup V] [Module ℝ V]
    (N : Submodule ℤ V) (σ : PointedCone ℝ V) : Prop :=
  ∃ S : Finset V, (↑S : Set V) ⊆ (N : Set V) ∧ σ = PointedCone.hull ℝ (S : Set V)

def IsStrictlyConvex {V : Type} [AddCommGroup V] [Module ℝ V] (σ : PointedCone ℝ V) : Prop :=
  ∀ v ∈ σ, -v ∈ σ → v = 0

def dualConeMonoid {V : Type} [AddCommGroup V] [Module ℝ V]
    (N : Submodule ℤ V) (σ : PointedCone ℝ V) : AddSubmonoid (dualZStructure N) where
  carrier := {m : dualZStructure N | ∀ v ∈ σ, 0 ≤ (m : Module.Dual ℝ V) v}
  zero_mem' _ _ := le_rfl
  add_mem' hm₁ hm₂ v hv := add_nonneg (hm₁ v hv) (hm₂ v hv)

noncomputable def toricInclusionHom (R : Type) [CommRing R] {V : Type} [AddCommGroup V]
    [Module ℝ V] (N : Submodule ℤ V) {τ σ : PointedCone ℝ V} (hτσ : τ ≤ σ) :
    AddMonoidAlgebra R (dualConeMonoid N σ) →+* AddMonoidAlgebra R (dualConeMonoid N τ) :=
  let h : dualConeMonoid N σ ≤ dualConeMonoid N τ :=
    fun _ hm v hv => hm v (hτσ hv)
  AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion h)

def IsFace {V : Type} [AddCommGroup V] [Module ℝ V] (τ σ : PointedCone ℝ V) : Prop :=
  ∃ m : Module.Dual ℝ V, (∀ v ∈ σ, 0 ≤ m v) ∧ (τ : Set V) = {v ∈ (σ : Set V) | m v = 0}

theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (N : Submodule ℤ V), IsZStructure N →
      ∀ (σ τ : PointedCone ℝ V),
        IsNRationalPolyhedral N σ → IsStrictlyConvex σ →
        IsNRationalPolyhedral N τ → IsStrictlyConvex τ →
        ∀ hτσ : τ ≤ σ,
          (∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R),
            IsOpenImmersion
              (Spec.map (CommRingCat.ofHom (toricInclusionHom R N hτσ)))) →
          IsFace τ σ := by
  sorry

end OMA.S_mo_306280

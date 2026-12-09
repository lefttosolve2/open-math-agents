import Mathlib.Algebra.Module.FinitePresentation

/-!
# Waldhausen's regular coherent groups: torsionfree non-examples and product closure

Source: https://mathoverflow.net/questions/235346

Following Waldhausen (*Algebraic K-Theory of generalized free products III, IV*, Section 19),
a ring `R` is called *(right) regular coherent* if every finitely presented right `R`-module
has a finite resolution by finitely generated projective right `R`-modules, and *(right)
regular Noetherian* if it is regular coherent and every finitely generated right `R`-module is
finitely presented. A group `G` is called *regular coherent* if the group algebra `R[G]` is
regular coherent for every regular Noetherian ring `R`.

We formalize the product-closure question (Question 2): if `G₁` and `G₂` are regular coherent,
is `G₁ × G₂` regular coherent? Because every regular coherent group is torsion-free, any
counterexample `G₁ × G₂` is also a torsion-free group that is not regular coherent (answering
Question 1 affirmatively).
-/

namespace OMA.S_mo_235346

open MulOpposite

/-- A finite resolution `0 → P_n → ⋯ → P_1 → P_0 → M → 0` of a right `R`-module `M` by
finitely generated projective right `R`-modules, encoded as a chain complex vanishing in
degrees strictly above `length`. -/
structure FGProjResolution (R : Type) [Ring R]
    (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] : Type 1 where
  length : ℕ
  obj : ℕ → Type
  [instAdd : ∀ i, AddCommGroup (obj i)]
  [instMod : ∀ i, Module Rᵐᵒᵖ (obj i)]
  [instFinite : ∀ i, Module.Finite Rᵐᵒᵖ (obj i)]
  [instProj : ∀ i, Module.Projective Rᵐᵒᵖ (obj i)]
  vanish : ∀ i, length < i → Subsingleton (obj i)
  d : ∀ i, obj (i + 1) →ₗ[Rᵐᵒᵖ] obj i
  aug : obj 0 →ₗ[Rᵐᵒᵖ] M
  aug_surjective : Function.Surjective aug
  exact_zero : Function.Exact (d 0) aug
  exact_succ : ∀ i, Function.Exact (d (i + 1)) (d i)

/-- A ring `R` is (right) regular coherent if every finitely presented right `R`-module has a
finite resolution by finitely generated projective right `R`-modules. -/
def IsRegularCoherentRing (R : Type) [Ring R] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M],
    Module.FinitePresentation Rᵐᵒᵖ M → Nonempty (FGProjResolution R M)

/-- A ring `R` is (right) regular Noetherian if it is (right) regular coherent and every
finitely generated right `R`-module is finitely presented. -/
def IsRegularNoetherianRing (R : Type) [Ring R] : Prop :=
  IsRegularCoherentRing R ∧
    ∀ (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M],
      Module.Finite Rᵐᵒᵖ M → Module.FinitePresentation Rᵐᵒᵖ M

/-- A group `G` is regular coherent in the sense of Waldhausen if for every (right) regular
Noetherian ring `R`, the group algebra `R[G]` is (right) regular coherent. -/
def IsRegularCoherentGroup (G : Type) [Group G] : Prop :=
  ∀ (R : Type) [Ring R],
    IsRegularNoetherianRing R → IsRegularCoherentRing (MonoidAlgebra R G)

theorem main :
    ∀ (G₁ G₂ : Type) [Group G₁] [Group G₂],
      IsRegularCoherentGroup G₁ →
      IsRegularCoherentGroup G₂ →
      IsRegularCoherentGroup (G₁ × G₂) := by
  sorry

end OMA.S_mo_235346

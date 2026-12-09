import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# MathOverflow 446138: Inverse image Weil divisor on a toric variety as a Cartier divisor

Source: https://mathoverflow.net/questions/446138

Let `X` be a normal toric variety over an algebraically closed field `k`, presented via a finite
rational polyhedral fan `F` in `ℚ^d` with character and cocharacter lattices `ℤ^d` (Fulton,
*Introduction to Toric Varieties*, Section 1.4; Cox, Little, and Schenck, *Toric Varieties*,
Theorem 3.1.5), and let `D` be a torus-invariant prime Weil divisor corresponding to a primitive
ray generator `ρ` of `F`. Let `π : X̃ → X` be a toric resolution of singularities corresponding to
a smooth fan refinement `F'` of `F` with the same support, such that the support (reduced closed
subscheme) of the scheme-theoretic inverse image `π⁻¹(D)` is an effective Cartier divisor on `X̃`.

Is the scheme-theoretic inverse image `π⁻¹(D)` necessarily a Cartier divisor on `X̃`?
-/

namespace OMA.S_mo_446138

def latticePair {d : ℕ} (m n : Fin d → ℤ) : ℤ :=
  ∑ i, m i * n i

def intToRatVec {d : ℕ} (n : Fin d → ℤ) : Fin d → ℚ :=
  fun i => (n i : ℚ)

def ratPair {d : ℕ} (m : Fin d → ℤ) (v : Fin d → ℚ) : ℚ :=
  ∑ i, (m i : ℚ) * v i

def coneHull {d : ℕ} (σ : Finset (Fin d → ℤ)) : Set (Fin d → ℚ) :=
  {v | ∃ c : (Fin d → ℤ) → ℚ, (∀ r ∈ σ, 0 ≤ c r) ∧ v = ∑ r ∈ σ, c r • intToRatVec r}

def IsStronglyConvex {d : ℕ} (σ : Finset (Fin d → ℤ)) : Prop :=
  ∀ v ∈ coneHull σ, -v ∈ coneHull σ → v = 0

def dualSubmonoid {d : ℕ} (σ : Finset (Fin d → ℤ)) : AddSubmonoid (Fin d → ℤ) where
  carrier := {m | ∀ v ∈ coneHull σ, 0 ≤ ratPair m v}
  zero_mem' := fun v _ =>
    Finset.sum_nonneg fun i _ =>
      le_of_eq (Eq.symm ((congrArg (· * v i) Int.cast_zero).trans (zero_mul (v i))))
  add_mem' := fun {m₁ m₂} h₁ h₂ v hv =>
    let heq : ratPair (m₁ + m₂) v = ratPair m₁ v + ratPair m₂ v :=
      (Finset.sum_congr rfl fun i _ =>
        (congrArg (· * v i) (Int.cast_add (m₁ i) (m₂ i))).trans
          (add_mul (m₁ i : ℚ) (m₂ i : ℚ) (v i))).trans
        Finset.sum_add_distrib
    heq.symm ▸ add_nonneg (h₁ v hv) (h₂ v hv)

def IsFace {d : ℕ} (τ σ : Finset (Fin d → ℤ)) : Prop :=
  ∃ m ∈ dualSubmonoid σ, coneHull τ = {v ∈ coneHull σ | ratPair m v = 0}

structure RationalFan (d : ℕ) where
  cones : Finset (Finset (Fin d → ℤ))
  nonempty : cones.Nonempty
  stronglyConvex : ∀ σ ∈ cones, IsStronglyConvex σ
  faces_mem : ∀ σ ∈ cones, ∀ m ∈ dualSubmonoid σ,
    ∃ τ ∈ cones, coneHull τ = {v ∈ coneHull σ | ratPair m v = 0}
  inter_isFace : ∀ σ₁ ∈ cones, ∀ σ₂ ∈ cones,
    ∃ τ ∈ cones, coneHull τ = coneHull σ₁ ∩ coneHull σ₂ ∧ IsFace τ σ₁ ∧ IsFace τ σ₂

def fanSupport {d : ℕ} (F : RationalFan d) : Set (Fin d → ℚ) :=
  ⋃ σ ∈ F.cones, coneHull σ

def IsSmoothCone {d : ℕ} (σ : Finset (Fin d → ℤ)) : Prop :=
  ∃ (B : Module.Basis (Fin d) ℤ (Fin d → ℤ)) (S : Finset (Fin d)),
    coneHull σ = coneHull (S.image B)

def IsSmoothFan {d : ℕ} (F : RationalFan d) : Prop :=
  ∀ σ ∈ F.cones, IsSmoothCone σ

def IsToricResolution {d : ℕ} (F' F : RationalFan d) : Prop :=
  IsSmoothFan F' ∧
  (∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, coneHull τ ⊆ coneHull σ) ∧
  fanSupport F' = fanSupport F

def IsPrimitiveVector {d : ℕ} (ρ : Fin d → ℤ) : Prop :=
  ρ ≠ 0 ∧ ∀ (c : ℤ) (v : Fin d → ℤ), ρ = c • v → c = 1 ∨ c = -1

def IsFanRay {d : ℕ} (F : RationalFan d) (ρ : Fin d → ℤ) : Prop :=
  IsPrimitiveVector ρ ∧ ∃ γ ∈ F.cones, coneHull γ = coneHull {ρ}

abbrev ConeAlgebra (k : Type) [CommRing k] {d : ℕ} (σ : Finset (Fin d → ℤ)) : Type :=
  AddMonoidAlgebra k (dualSubmonoid σ)

def dualInclusion {d : ℕ} {τ σ : Finset (Fin d → ℤ)}
    (h : coneHull τ ⊆ coneHull σ) : dualSubmonoid σ →+ dualSubmonoid τ where
  toFun m := ⟨m.1, fun v hv => m.2 v (h hv)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def coneAlgebraMap (k : Type) [CommRing k] {d : ℕ}
    {τ σ : Finset (Fin d → ℤ)} (h : coneHull τ ⊆ coneHull σ) :
    ConeAlgebra k σ →+* ConeAlgebra k τ :=
  AddMonoidAlgebra.mapDomainRingHom k (dualInclusion h)

noncomputable def primeDivisorIdeal (k : Type) [CommRing k] {d : ℕ}
    (σ : Finset (Fin d → ℤ)) (ρ : Fin d → ℤ) : Ideal (ConeAlgebra k σ) :=
  @ite _ (intToRatVec ρ ∈ coneHull σ) (Classical.propDecidable _)
    (Ideal.span {f | ∃ m : dualSubmonoid σ,
      0 < latticePair m.1 ρ ∧ f = AddMonoidAlgebra.single m 1})
    ⊤

noncomputable def inverseImageIdeal (k : Type) [CommRing k] {d : ℕ}
    {τ σ : Finset (Fin d → ℤ)} (h : coneHull τ ⊆ coneHull σ)
    (ρ : Fin d → ℤ) : Ideal (ConeAlgebra k τ) :=
  Ideal.map (coneAlgebraMap k h) (primeDivisorIdeal k σ ρ)

def IsLocallyCartierIdeal {A : Type} [CommRing A] (I : Ideal A) : Prop :=
  ∀ P : Ideal A, P.IsPrime →
    ∃ s : A, s ∉ P ∧
      ∃ f : Localization.Away s,
        f ∈ nonZeroDivisors (Localization.Away s) ∧
        Ideal.map (algebraMap A (Localization.Away s)) I = Ideal.span {f}

def IsSupportCartier (k : Type) [CommRing k] {d : ℕ}
    (F' F : RationalFan d) (ρ : Fin d → ℤ) : Prop :=
  ∀ τ ∈ F'.cones, ∀ σ ∈ F.cones, ∀ (h : coneHull τ ⊆ coneHull σ),
    IsLocallyCartierIdeal (inverseImageIdeal k h ρ).radical

def IsInverseImageCartier (k : Type) [CommRing k] {d : ℕ}
    (F' F : RationalFan d) (ρ : Fin d → ℤ) : Prop :=
  ∀ τ ∈ F'.cones, ∀ σ ∈ F.cones, ∀ (h : coneHull τ ⊆ coneHull σ),
    IsLocallyCartierIdeal (inverseImageIdeal k h ρ)

theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (d : ℕ) (F F' : RationalFan d)
      (ρ : Fin d → ℤ),
      IsFanRay F ρ →
      IsToricResolution F' F →
      IsSupportCartier k F' F ρ →
      IsInverseImageCartier k F' F ρ := by
  sorry

end OMA.S_mo_446138

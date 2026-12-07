import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# Norm in the fundamental representations of Lie algebras

Source: https://mathoverflow.net/questions/55368

Formalizes Question 2 (the exact vanishing identity for the weighted alternating sum of the
squared norms `⟨v(w) | v(w)⟩` over all weights `w` of any fundamental representation of any
finite-dimensional complex simple Lie algebra, with standard Chevalley generators
`[E_i⁺, E_i⁻] = H_i`, contravariant Hermitian inner product `(E_i⁺)† = E_i⁻`, and strictly
dominant weight `ω₀`); Question 1 asks informally for a simple closed-form expression and is not
a binary statement.
-/

namespace OMA.S_mo_55368

universe u v

open LieAlgebra LieAlgebra.IsKilling LieModule

/-- A symmetric, Weyl-invariant `ℂ`-bilinear form `⟨·, ·⟩` on the dual Cartan space `H*` that is
real and strictly positive definite on roots. -/
def IsInvariantWeightForm {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [IsSimple ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (B : Module.Dual ℂ H →ₗ[ℂ] Module.Dual ℂ H →ₗ[ℂ] ℂ) : Prop :=
  (∀ φ ψ : Module.Dual ℂ H, B φ ψ = B ψ φ) ∧
  (∀ (α : H.root) (φ ψ : Module.Dual ℂ H),
    B ((rootSystem H).reflection α φ) ((rootSystem H).reflection α ψ) = B φ ψ) ∧
  (∀ α : H.root,
    0 < (B ((rootSystem H).root α) ((rootSystem H).root α)).re ∧
      (B ((rootSystem H).root α) ((rootSystem H).root α)).im = 0)

/-- Standard Chevalley raising and lowering generators `E_i⁺, E_i⁻` attached to a base `b` of
simple roots of `(L, H)`, satisfying `E_i⁺ ∈ L_{α_i}`, `E_i⁻ ∈ L_{-α_i}`, and
`[E_i⁺, E_i⁻] = H_i` (the coroot of `α_i`). -/
def IsChevalleySystem {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [IsSimple ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (rootSystem H).Base) (Eplus Eminus : b.support → L) : Prop :=
  ∀ i : b.support,
    Eplus i ∈ rootSpace H i.1.1 ∧
    Eminus i ∈ rootSpace H (-i.1.1) ∧
    ⁅Eplus i, Eminus i⁆ = (coroot i.1.1 : L)

/-- A nonzero highest-weight vector `v₀ = |Λ⟩` of fundamental highest weight `Λ = ϖ_{i₀}` (defined
by `Λ(H_j) = δ_{j, i₀}`) annihilated by all simple raising operators `E_i⁺`. -/
def IsFundamentalHighestWeight {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [IsSimple ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (rootSystem H).Base) (Eplus : b.support → L)
    {V : Type v} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    (i₀ : b.support) (Λ : Module.Dual ℂ H) (v₀ : V) : Prop :=
  (letI := Classical.propDecidable
   ∀ j : b.support, Λ (coroot j.1.1) = if j = i₀ then 1 else 0) ∧
  v₀ ≠ 0 ∧
  (∀ h : H, ⁅(h : L), v₀⁆ = Λ h • v₀) ∧
  (∀ i : b.support, ⁅Eplus i, v₀⁆ = 0)

/-- The Hermitian inner product `⟨· | ·⟩` on `V` is contravariant with respect to the Chevalley
generators: `(E_i⁺)† = E_i⁻`. -/
def IsContravariantForm {L : Type u} [LieRing L] [LieAlgebra ℂ L]
    {ι : Type u} (Eplus Eminus : ι → L)
    (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] : Prop :=
  ∀ (i : ι) (x y : V), inner ℂ ⁅Eplus i, x⁆ y = inner ℂ x ⁅Eminus i, y⁆

/-- A weight `ω₀ ∈ H*` is strictly dominant if `⟨ω₀, α_i⟩` is a positive real number for every
simple root `α_i` (ensuring `⟨w - w_a, ω₀⟩ ≠ 0` and `⟨ω₀, β⟩ > 0` for all positive roots `β`). -/
def IsStrictlyDominantWeight {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [IsSimple ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (rootSystem H).Base) (B : Module.Dual ℂ H →ₗ[ℂ] Module.Dual ℂ H →ₗ[ℂ] ℂ)
    (ω₀ : Module.Dual ℂ H) : Prop :=
  ∀ i : b.support,
    0 < (B ω₀ ((rootSystem H).root i.1)).re ∧ (B ω₀ ((rootSystem H).root i.1)).im = 0

/-- The weight space `V_w = {x ∈ V | ∀ h ∈ H, h · x = w(h) x}` of a weight `w ∈ H*`. -/
def repWeightSpace {L : Type u} [LieRing L] [LieAlgebra ℂ L] (H : LieSubalgebra ℂ L)
    (V : Type v) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    (w : Module.Dual ℂ H) : Set V :=
  {x : V | ∀ h : H, ⁅(h : L), x⁆ = w h • x}

/-- The set of weights of `V` (those `w ∈ H*` admitting a nonzero weight vector in `V`). -/
def repWeights {L : Type u} [LieRing L] [LieAlgebra ℂ L] (H : LieSubalgebra ℂ L)
    (V : Type v) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] :
    Set (Module.Dual ℂ H) :=
  {w | ∃ x ∈ repWeightSpace H V w, x ≠ 0}

/-- Iterated lowering action `E_{i_n}⁻ ⋯ E_{i_1}⁻ |Λ⟩` along `σ = [i_1, ..., i_n]`. -/
def applyLowering {L : Type u} [LieRing L] {ι : Type u} (Eminus : ι → L)
    {V : Type v} [AddCommGroup V] [LieRingModule L V] : V → List ι → V
  | x, [] => x
  | x, i :: rest => applyLowering Eminus ⁅Eminus i, x⁆ rest

/-- The intermediate weights `[w_1, ..., w_n]` (with `w_1 = Λ` and `w_{a+1} = w_a - α_{i_a}`)
encountered before reaching `w_{n+1} = w` along `σ = [i_1, ..., i_n]`. -/
noncomputable def visitedWeights {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [IsSimple ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    {b : (rootSystem H).Base} : Module.Dual ℂ H → List b.support → List (Module.Dual ℂ H)
  | _, [] => []
  | cur, i :: rest => cur :: visitedWeights H (cur - (rootSystem H).root i.1) rest

/-- The terminal weight `w_{n+1} = Λ - (α_{i_1} + ⋯ + α_{i_n})` of `σ = [i_1, ..., i_n]`. -/
noncomputable def endWeight {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [IsSimple ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    {b : (rootSystem H).Base} : Module.Dual ℂ H → List b.support → Module.Dual ℂ H
  | cur, [] => cur
  | cur, i :: rest => endWeight H (cur - (rootSystem H).root i.1) rest

/-- The unique step count `n` of lowering sequences from `Λ` to `w` (or `0` if none exists). -/
noncomputable def loweringLength {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [IsSimple ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (rootSystem H).Base) (Λ w : Module.Dual ℂ H) : ℕ :=
  letI := Classical.propDecidable
  if h : ∃ n : ℕ, ∃ σ : Fin n → b.support, endWeight H Λ (List.ofFn σ) = w then
    Classical.choose h
  else 0

/-- The vector `|v(w)⟩ = ∑_σ (∏_{a=1}^n ⟨w - w_a, ω₀⟩⁻¹) E_{i_n}⁻ ⋯ E_{i_1}⁻ |Λ⟩` in `V_w`. -/
noncomputable def weightPathVector {L : Type u} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [IsSimple ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (rootSystem H).Base) (B : Module.Dual ℂ H →ₗ[ℂ] Module.Dual ℂ H →ₗ[ℂ] ℂ)
    {V : Type v} [AddCommGroup V] [Module ℂ V] [LieRingModule L V]
    (Eminus : b.support → L) (Λ ω₀ : Module.Dual ℂ H) (v₀ : V)
    (w : Module.Dual ℂ H) : V :=
  letI := Classical.propDecidable
  ∑ σ : Fin (loweringLength H b Λ w) → b.support,
    if endWeight H Λ (List.ofFn σ) = w then
      (((visitedWeights H Λ (List.ofFn σ)).map fun wa => B (w - wa) ω₀).prod)⁻¹ •
        applyLowering Eminus v₀ (List.ofFn σ)
    else 0

/-- The finite set of positive roots `β > 0` with respect to the base `b`. -/
noncomputable def posRoots {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [IsSimple ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (rootSystem H).Base) : Finset H.root :=
  letI := Classical.propDecidable
  Finset.univ.filter fun β : H.root => b.IsPos β

/-- In every fundamental representation of a finite-dimensional complex simple Lie algebra with
highest weight `Λ` and strictly dominant weight `ω₀`,
`∑_w (-1)^n ⟨v(w) | v(w)⟩ ∏_{β > 0} ⟨ω₀, β⟩^{-2⟨w, β⟩ / ⟨β, β⟩} = 0`. -/
theorem main :
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsSimple ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (rootSystem H).Base)
    (B : Module.Dual ℂ H →ₗ[ℂ] Module.Dual ℂ H →ₗ[ℂ] ℂ)
    (Eplus Eminus : b.support → L)
    (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] [LieModule.IsIrreducible ℂ L V]
    (i₀ : b.support) (Λ ω₀ : Module.Dual ℂ H) (v₀ : V),
    IsInvariantWeightForm H B →
    IsChevalleySystem H b Eplus Eminus →
    IsFundamentalHighestWeight H b Eplus i₀ Λ v₀ →
    IsContravariantForm Eplus Eminus V →
    IsStrictlyDominantWeight H b B ω₀ →
    ∑ᶠ w ∈ repWeights H V,
      (-1 : ℝ) ^ loweringLength H b Λ w *
        (inner ℂ (weightPathVector H b B Eminus Λ ω₀ v₀ w)
          (weightPathVector H b B Eminus Λ ω₀ v₀ w)).re *
        ∏ β ∈ posRoots H b,
          (B ω₀ ((rootSystem H).root β)).re ^
            (-(2 * (B w ((rootSystem H).root β)).re /
              (B ((rootSystem H).root β) ((rootSystem H).root β)).re)) = 0 := by
  sorry

end OMA.S_mo_55368

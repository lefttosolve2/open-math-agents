import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Relative Hilbert scheme of two points for a higher-dimensional Lefschetz fibration

Source: https://mathoverflow.net/questions/366916

For a smooth complex surface `E` and a holomorphic Lefschetz fibration `π : E → ℂ` with singular
fiber `E₀` over `0 ∈ ℂ`, Donaldson and Smith proved that the relative Hilbert scheme of `n` points
in the fibers is smooth and the induced projection to `ℂ` is a nodal degeneration with singular
fiber over `0` (locally modeled near each critical point on `(z₀, z₁, w) ↦ z₀² + z₁²`).
MathOverflow question 366916 asks whether this extends to the relative Hilbert scheme
`Hilb²(E, π)` of two points on the same fiber when `E` has complex dimension `d ≥ 3`.

Conventions:
* A smooth complex `d`-manifold `E` is a Hausdorff manifold modeled on `CSpace d = (Fin d → ℂ)`
  satisfying `IsManifold (cModel d) ∞ E` (over `ℂ`, `C^∞` chart transitions are holomorphic).
* `IsLefschetzFibration d π` means that `π : E → ℂ` is holomorphic with a unique critical point
  `p₀` satisfying `π p₀ = 0` and admitting local biholomorphic coordinates `φ` centered at `0` in
  which `π x = ∑ i : Fin d, (φ x i) ^ 2`.
* `Hilb2Rel d E π` is the relative Hilbert scheme (Douady space) of length-`2` zero-dimensional
  complex-analytic subspaces contained scheme-theoretically in a fiber of `π`: elements are
  families of ideals `I x` in the holomorphic germ stalks `HolGerm d E x` with finite support,
  total colength `∑ᶠ x, finrank ℂ (HolGerm d E x ⧸ I x) = 2`, and `[π - t]_x ∈ I x` at every `x`
  for a fiber parameter `t : ℂ` (defining the induced fibration `hilbProj : Hilb2Rel d E π → ℂ`).
* The complex manifold structure on `Hilb2Rel d E π` is uniquely determined up to biholomorphism
  by the Douady/Hilbert functor of points `IsHolomorphicFamily`: a map `γ : S → Hilb2Rel d E π`
  from an open subset `S ⊆ ℂ^m` is holomorphic if and only if its support is upper semicontinuous
  and the quotient algebras locally possess a holomorphic frame `{1, g}` in which every local
  holomorphic function on `E` expands with holomorphic coefficients.
* `IsMorseBottNodalDegeneration d π₂` is the dimension-`d` extension of Donaldson and Smith's
  nodal degeneration with singular fiber over `0`: `π₂` is holomorphic, its critical locus is
  nonempty and contained in `π₂⁻¹(0)`, and every critical point admits local biholomorphic
  coordinates `ψ` centered at `0` in `ℂ^(2d - 1)` in which `π₂ y = ∑_{i < d} (ψ y i) ^ 2` (a
  holomorphic Morse-Bott ordinary-double-point degeneration of transverse rank `d` along a smooth
  `(d - 1)`-dimensional critical locus, reducing for `d = 2` to `z₀² + z₁²`).
-/

namespace OMA.S_mo_366916

open scoped ContDiff Manifold Topology

/-- Standard complex coordinate space `ℂ^n`. -/
abbrev CSpace (n : ℕ) : Type := Fin n → ℂ

/-- Boundaryless complex manifold model on `ℂ^n`. -/
noncomputable abbrev cModel (n : ℕ) : ModelWithCorners ℂ (CSpace n) (CSpace n) :=
  modelWithCornersSelf ℂ (CSpace n)

/-- Predicate that `f : E → ℂ` is holomorphic on an open neighborhood of `x`. -/
def IsHolGermAt (d : ℕ) (E : Type) [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    (x : E) (f : E → ℂ) : Prop :=
  ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) f U

/-- The stalk `𝒪_{E, x}` of germs of holomorphic functions at `x ∈ E`, as a subring of
`Filter.Germ (𝓝 x) ℂ`. -/
def HolGerm (d : ℕ) (E : Type) [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    (x : E) : Subring (Filter.Germ (𝓝 x) ℂ) where
  carrier := {g | ∃ f : E → ℂ, IsHolGermAt d E x f ∧ (f : Filter.Germ (𝓝 x) ℂ) = g}
  mul_mem' := fun ⟨f₁, ⟨U₁, hU₁, hx₁, hf₁⟩, e₁⟩ ⟨f₂, ⟨U₂, hU₂, hx₂, hf₂⟩, e₂⟩ =>
    ⟨f₁ * f₂, ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩,
      (hf₁.mono Set.inter_subset_left).mul (hf₂.mono Set.inter_subset_right)⟩,
      e₁ ▸ e₂ ▸ rfl⟩
  one_mem' :=
    ⟨fun _ => 1, ⟨Set.univ, isOpen_univ, Set.mem_univ x, mdifferentiableOn_const⟩, rfl⟩
  add_mem' := fun ⟨f₁, ⟨U₁, hU₁, hx₁, hf₁⟩, e₁⟩ ⟨f₂, ⟨U₂, hU₂, hx₂, hf₂⟩, e₂⟩ =>
    ⟨f₁ + f₂, ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩,
      (hf₁.mono Set.inter_subset_left).add (hf₂.mono Set.inter_subset_right)⟩,
      e₁ ▸ e₂ ▸ rfl⟩
  zero_mem' :=
    ⟨fun _ => 0, ⟨Set.univ, isOpen_univ, Set.mem_univ x, mdifferentiableOn_const⟩, rfl⟩
  neg_mem' := fun ⟨f, ⟨U, hU, hx, hf⟩, e⟩ =>
    ⟨-f, ⟨U, hU, hx, hf.neg⟩, e ▸ rfl⟩

/-- Canonical `ℂ`-algebra structure on the holomorphic germ stalk `𝒪_{E, x}` via constant germs. -/
instance instAlgebraHolGerm (d : ℕ) (E : Type) [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    (x : E) : Algebra ℂ (HolGerm d E x) :=
  RingHom.toAlgebra
    { toFun := fun c =>
        ⟨((fun _ : E => c) : Filter.Germ (𝓝 x) ℂ), fun _ => c,
          ⟨Set.univ, isOpen_univ, Set.mem_univ x, mdifferentiableOn_const⟩, rfl⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

/-- The holomorphic germ of `f : E → ℂ` at `x` belongs to the stalk ideal `I ⊆ 𝒪_{E, x}`. -/
def GermInIdeal (d : ℕ) {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {x : E} (I : Ideal (HolGerm d E x)) (f : E → ℂ) : Prop :=
  ∃ h : IsHolGermAt d E x f, (⟨(f : Filter.Germ (𝓝 x) ℂ), f, h, rfl⟩ : HolGerm d E x) ∈ I

/-- The relative Hilbert scheme (Douady space) `Hilb²(E, π)` of zero-dimensional length-`2`
complex-analytic subspaces contained in a single fiber of `π : E → ℂ`. -/
structure Hilb2Rel (d : ℕ) (E : Type) [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    (π : E → ℂ) where
  ideal : ∀ x : E, Ideal (HolGerm d E x)
  finite_support : {x : E | ideal x ≠ ⊤}.Finite
  module_finite : ∀ x : E, Module.Finite ℂ (HolGerm d E x ⧸ ideal x)
  length_eq_two : (∑ᶠ x : E, Module.finrank ℂ (HolGerm d E x ⧸ ideal x)) = 2
  in_fiber : ∃ t : ℂ, ∀ x : E, GermInIdeal d (ideal x) (fun y => π y - t)

/-- Set-theoretic support of a length-`2` fiber subspace `Z`. -/
def Support {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (Z : Hilb2Rel d E π) : Set E :=
  {x : E | Z.ideal x ≠ ⊤}

/-- The induced fibration `π^{[2]} : Hilb²(E, π) → ℂ` sending a length-`2` fiber subspace to the
value of `π` on the fiber containing it. -/
noncomputable def hilbProj {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (Z : Hilb2Rel d E π) : ℂ :=
  Z.in_fiber.choose

/-- Congruence `f ≡ a + b · g` modulo the ideal sheaf of `Z` at every point of `Support Z`. -/
def ModEqLinear {d : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (Z : Hilb2Rel d E π) (g f : E → ℂ) (a b : ℂ) : Prop :=
  ∀ x ∈ Support Z, GermInIdeal d (Z.ideal x) (fun y => f y - a - b * g y)

/-- Douady/Hilbert holomorphic-family predicate characterizing holomorphic maps from an open set
`S ⊆ ℂ^m` into `Hilb²(E, π)` as locally free rank-`2` holomorphic families of fiber subspaces. -/
def IsHolomorphicFamily {d m : ℕ} {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    {π : E → ℂ} (S : Set (CSpace m)) (γ : CSpace m → Hilb2Rel d E π) : Prop :=
  ∀ s₀ ∈ S,
    (∀ U : Set E, IsOpen U → Support (γ s₀) ⊆ U →
      ∃ S₁ : Set (CSpace m), IsOpen S₁ ∧ s₀ ∈ S₁ ∧
        ∀ s ∈ S ∩ S₁, Support (γ s) ⊆ U) ∧
    ∃ (S₀ : Set (CSpace m)) (U₀ : Set E) (g : E → ℂ),
      IsOpen S₀ ∧ s₀ ∈ S₀ ∧ IsOpen U₀ ∧
      MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) g U₀ ∧
      (∀ s ∈ S ∩ S₀, Support (γ s) ⊆ U₀ ∧ ∀ a : ℂ, ¬ ModEqLinear (γ s) g g a 0) ∧
      ∀ (U : Set E) (f : E → ℂ), IsOpen U →
        MDifferentiableOn (cModel d) 𝓘(ℂ, ℂ) f U →
        ∀ s₁ ∈ S ∩ S₀, Support (γ s₁) ⊆ U →
          ∃ (S₁ : Set (CSpace m)) (a b : CSpace m → ℂ),
            IsOpen S₁ ∧ s₁ ∈ S₁ ∧ S₁ ⊆ S₀ ∧
            DifferentiableOn ℂ a (S ∩ S₁) ∧ DifferentiableOn ℂ b (S ∩ S₁) ∧
            ∀ s ∈ S ∩ S₁, ModEqLinear (γ s) g f (a s) (b s)

/-- `φ` restricts to a biholomorphism between an open set `W ⊆ M` and an open set `Ω ⊆ ℂ^m`. -/
def IsLocalBiholomorphism (m : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (CSpace m) M]
    (W : Set M) (Ω : Set (CSpace m)) (φ : M → CSpace m) : Prop :=
  IsOpen W ∧ IsOpen Ω ∧ Set.BijOn φ W Ω ∧
    MDifferentiableOn (cModel m) (cModel m) φ W ∧
    ∃ ψ : CSpace m → M, Set.MapsTo ψ Ω W ∧
      (∀ x ∈ W, ψ (φ x) = x) ∧ (∀ z ∈ Ω, φ (ψ z) = z) ∧
      MDifferentiableOn (cModel m) (cModel m) ψ Ω

/-- `x` is a critical point of a holomorphic map `f : M → ℂ`. -/
def IsCriticalPoint (m : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (CSpace m) M]
    (f : M → ℂ) (x : M) : Prop :=
  mfderiv (cModel m) 𝓘(ℂ, ℂ) f x = 0

/-- A holomorphic Lefschetz fibration `π : E → ℂ` on a complex `d`-manifold `E` with singular
fiber `E₀` over `0 ∈ ℂ` (unique nondegenerate complex Morse critical point lying over `0`). -/
def IsLefschetzFibration (d : ℕ) {E : Type} [TopologicalSpace E] [ChartedSpace (CSpace d) E]
    (π : E → ℂ) : Prop :=
  MDifferentiable (cModel d) 𝓘(ℂ, ℂ) π ∧
    ∃ p₀ : E, π p₀ = 0 ∧
      (∀ x : E, IsCriticalPoint d π x ↔ x = p₀) ∧
      ∃ (U : Set E) (V : Set (CSpace d)) (φ : E → CSpace d),
        p₀ ∈ U ∧ φ p₀ = 0 ∧ IsLocalBiholomorphism d U V φ ∧
        ∀ x ∈ U, π x = ∑ i : Fin d, (φ x i) ^ 2

/-- A holomorphic Morse-Bott nodal (ordinary-double-point) degeneration `π₂ : M → ℂ` of transverse
rank `d` on a `(2d - 1)`-dimensional complex manifold `M` with singular fiber over `0 ∈ ℂ`. -/
def IsMorseBottNodalDegeneration (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (CSpace (2 * d - 1)) M] (π₂ : M → ℂ) : Prop :=
  MDifferentiable (cModel (2 * d - 1)) 𝓘(ℂ, ℂ) π₂ ∧
    (∃ z : M, IsCriticalPoint (2 * d - 1) π₂ z) ∧
    (∀ z : M, IsCriticalPoint (2 * d - 1) π₂ z → π₂ z = 0) ∧
    ∀ z : M, IsCriticalPoint (2 * d - 1) π₂ z →
      ∃ (W : Set M) (Ω : Set (CSpace (2 * d - 1))) (ψ : M → CSpace (2 * d - 1)),
        z ∈ W ∧ ψ z = 0 ∧ IsLocalBiholomorphism (2 * d - 1) W Ω ψ ∧
        ∀ y ∈ W, π₂ y = ∑ i : Fin (2 * d - 1), if i.1 < d then (ψ y i) ^ 2 else 0

/-- Extension of Donaldson-Smith to `Hilb²(E, π)` for higher-dimensional Lefschetz fibrations
(`d ≥ 3`): `Hilb²(E, π)` is a smooth `(2d - 1)`-dimensional complex manifold (representing the
Douady/Hilbert functor of length-`2` fiber subspaces) and `π^{[2]} : Hilb²(E, π) → ℂ` is a
holomorphic Morse-Bott nodal degeneration of transverse rank `d` with singular fiber over `0`. -/
theorem main :
    ∀ (d : ℕ), 3 ≤ d →
      ∀ (E : Type) [TopologicalSpace E] [T2Space E]
        [ChartedSpace (CSpace d) E] [IsManifold (cModel d) ∞ E]
        (π : E → ℂ), IsLefschetzFibration d π →
        ∃ instTop : TopologicalSpace (Hilb2Rel d E π),
          let _ : TopologicalSpace (Hilb2Rel d E π) := instTop
          ∃ instChart : ChartedSpace (CSpace (2 * d - 1)) (Hilb2Rel d E π),
            let _ : ChartedSpace (CSpace (2 * d - 1)) (Hilb2Rel d E π) := instChart
            T2Space (Hilb2Rel d E π) ∧
            IsManifold (cModel (2 * d - 1)) ∞ (Hilb2Rel d E π) ∧
            (∀ (m : ℕ) (S : Set (CSpace m)), IsOpen S →
              ∀ γ : CSpace m → Hilb2Rel d E π,
                MDifferentiableOn (cModel m) (cModel (2 * d - 1)) γ S ↔
                  IsHolomorphicFamily S γ) ∧
            IsMorseBottNodalDegeneration d (hilbProj (d := d) (E := E) (π := π)) := by
  sorry

end OMA.S_mo_366916

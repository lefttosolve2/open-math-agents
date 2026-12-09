import Mathlib

/-!
# Quasidiagonality of a non-Hausdorff étale groupoid C*-algebra

Source: https://mathoverflow.net/questions/398376

Let `H` be a discrete group and `X = ℕ ∪ {∞}` the one-point compactification of `ℕ`.
Consider the étale groupoid `G = (H × {∞}) ⊔ ℕ` over `X` which is a group bundle with
trivial isotropy at every `k ∈ ℕ` and isotropy `H` at `∞`.

Question: Can `C_r*(G)` be quasi-diagonal while `H` is non-amenable?
-/

namespace OMA.S_mo_398376

open scoped ENNReal

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩

/-- The Hilbert space `ℓ²(H)` over `ℂ`. -/
abbrev l2 (H : Type) : Type := lp (fun _ : H => ℂ) 2

/-- Basis of open bisections generating the non-Hausdorff étale topology on `G = (H × {∞}) ⊔ ℕ`. -/
def groupoidBasis (H : Type) : Set (Set (H ⊕ ℕ)) :=
  {U | (∃ (h : H) (N : ℕ), U = {Sum.inl h} ∪ {x | ∃ k : ℕ, N ≤ k ∧ x = Sum.inr k}) ∨
    (∃ k : ℕ, U = {Sum.inr k})}

/-- The étale groupoid topology on `G = (H × {∞}) ⊔ ℕ`. -/
abbrev groupoidTopology (H : Type) : TopologicalSpace (H ⊕ ℕ) :=
  TopologicalSpace.generateFrom (groupoidBasis H)

/-- A Connes generator of `C_c(G)`: a function supported on an open Hausdorff subset `U ⊆ G`
whose restriction to `U` is continuous with compact support. -/
def IsConnesGenerator (H : Type) (f : H ⊕ ℕ → ℂ) : Prop :=
  letI : TopologicalSpace (H ⊕ ℕ) := groupoidTopology H
  ∃ U : Set (H ⊕ ℕ), IsOpen U ∧ T2Space U ∧
    Continuous (fun x : U => f x.1) ∧
    HasCompactSupport (fun x : U => f x.1) ∧
    ∀ x, x ∉ U → f x = 0

/-- The direct sum of the regular representations `λ_∞` on `ℓ²(H)` and `λ_k` on `ℂ` (`k ∈ ℕ`). -/
def IsGroupoidRegRep {H : Type} [Group H] (f : H ⊕ ℕ → ℂ)
    (p : (l2 H →L[ℂ] l2 H) × BoundedContinuousFunction ℕ ℂ) : Prop :=
  (∀ (ξ : l2 H) (g : H), (p.1 ξ) g = ∑' h : H, f (Sum.inl h) * ξ (h⁻¹ * g)) ∧
  (∀ k : ℕ, p.2 k = f (Sum.inr k))

/-- The reduced groupoid C*-algebra `C_r*(G)` inside `B(ℓ²(H)) × ℓ∞(ℕ)`. -/
noncomputable def ReducedGroupoidCStar (H : Type) [Group H] :
    StarSubalgebra ℂ ((l2 H →L[ℂ] l2 H) × BoundedContinuousFunction ℕ ℂ) :=
  (StarAlgebra.adjoin ℂ
    {p | ∃ f : H ⊕ ℕ → ℂ, IsConnesGenerator H f ∧ IsGroupoidRegRep f p}).topologicalClosure

/-- The finite-dimensional matrix C*-algebra `M_k(ℂ)` with operator norm. -/
abbrev MatC (k : ℕ) : Type :=
  EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)

/-- Complete positivity of a linear map `φ : A → M_k(ℂ)`. -/
def IsCompletelyPositive {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {k : ℕ}
    (φ : A →ₗ[ℂ] MatC k) : Prop :=
  (∀ a : A, φ (star a) = star (φ a)) ∧
  ∀ (m : ℕ) (Y : Matrix (Fin m) (Fin m) A) (v : Fin m → EuclideanSpace ℂ (Fin k)),
    0 ≤ (∑ i : Fin m, ∑ j : Fin m,
      inner ℂ (v i) (φ ((Y.conjTranspose * Y) i j) (v j))).re

/-- Quasidiagonality of a C*-algebra `A` via contractive completely positive maps into `M_k(ℂ)`. -/
def IsQuasidiagonal (A : Type*) [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] : Prop :=
  ∃ (k : ℕ → ℕ) (φ : ∀ n, A →ₗ[ℂ] MatC (k n)),
    (∀ n, IsCompletelyPositive (φ n)) ∧
    (∀ n (a : A), ‖φ n a‖ ≤ ‖a‖) ∧
    (∀ a : A, Filter.Tendsto (fun n => ‖φ n a‖) Filter.atTop (nhds ‖a‖)) ∧
    (∀ a b : A, Filter.Tendsto (fun n => ‖φ n (a * b) - φ n a * φ n b‖)
      Filter.atTop (nhds 0))

/-- Amenability of a discrete group `H`: existence of a left-invariant mean on bounded
real-valued functions on `H`. -/
def IsAmenable (H : Type) [Group H] : Prop :=
  ∃ m : (H → ℝ) → ℝ,
    (∀ f g : H → ℝ, BddAbove (Set.range (fun x => |f x|)) →
      BddAbove (Set.range (fun x => |g x|)) → m (f + g) = m f + m g) ∧
    (∀ (c : ℝ) (f : H → ℝ), BddAbove (Set.range (fun x => |f x|)) →
      m (fun x => c * f x) = c * m f) ∧
    m (fun _ => 1) = 1 ∧
    (∀ f : H → ℝ, BddAbove (Set.range (fun x => |f x|)) → (∀ x, 0 ≤ f x) → 0 ≤ m f) ∧
    (∀ (h : H) (f : H → ℝ), BddAbove (Set.range (fun x => |f x|)) →
      m (fun x => f (h⁻¹ * x)) = m f)

theorem main :
    ∃ (H : Type) (_ : Group H),
      IsQuasidiagonal (ReducedGroupoidCStar H) ∧ ¬ IsAmenable H := by
  sorry

end OMA.S_mo_398376

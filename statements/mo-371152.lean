import Mathlib

/-!
# A spectral estimate for the Riesz-potential commutator
Source: https://mathoverflow.net/questions/371152
Credit: @treybeathard-jpg

Use real orthonormal eigensections for the source and target nonnegative
self-adjoint Laplacians A, B on the respective tensor bundles. For
example take Laplace-type operators on a closed Riemannian manifold.
The standard compact elliptic spectral theorem supplies these bases
outside Lean (see https://math.ecnu.edu.cn/~bliu/files/Note%20on%20Global%20Analysis%20on%20Manifolds.pdf#page=90).
Write A eᵢ = aᵢ² eᵢ, B fⱼ = bⱼ² fⱼ, with nonnegative frequencies,
and Dⱼᵢ = ⟨fⱼ, ∇eᵢ⟩. The result holds for arbitrary real arrays, so the
gradient need not be bounded on L².

The displayed heat integral in the question diverges on harmonic modes
and has a factor √π on positive modes. We use the normalized inverse
square root, zero on harmonic modes. First give the exact coefficients of
K = ∇ A⁻¹ᐟ² − B⁻¹ᐟ² ∇ in terms of R = B∇ − ∇A and the harmonic blocks H.
Then estimate B¹ᐟ²(K−H) on arbitrary finite spectral inputs, with the
full squared output norm summed over all target modes. The bound M is
on the ordinary differential commutator R applied after A⁻¹ᐟ², projected
off the target kernel. The estimate only uses this relative bound and
positive frequency gaps α, β. No geometric bound on M is assumed in the
identity. The norm estimate gives the bounded extension by density.
-/

namespace OMA.S_mo_371152

open MeasureTheory Set Matrix
open scoped Matrix.Norms.L2Operator

variable {I J : Type*}

noncomputable def comm (a : I → ℝ) (b : J → ℝ) (D : J → I → ℝ)
    (j : J) (i : I) : ℝ := (a i)⁻¹ * D j i - (b j)⁻¹ * D j i

noncomputable def raw (a : I → ℝ) (b : J → ℝ) (D : J → I → ℝ)
    (j : J) (i : I) : ℝ := (b j ^ 2 - a i ^ 2) * D j i

noncomputable def harmonic (a : I → ℝ) (b : J → ℝ) (D : J → I → ℝ)
    (j : J) (i : I) : ℝ :=
  (if b j = 0 then (a i)⁻¹ * D j i else 0) -
    (if a i = 0 then (b j)⁻¹ * D j i else 0)

noncomputable def relative (a : I → ℝ) (b : J → ℝ) (D : J → I → ℝ)
    (j : J) (i : I) : ℝ := if b j = 0 then 0 else raw a b D j i / a i

noncomputable def weighted (a : I → ℝ) (b : J → ℝ) (D : J → I → ℝ)
    (j : J) (i : I) : ℝ := b j * (comm a b D j i - harmonic a b D j i)

theorem main :
    (¬ IntegrableOn (fun t : ℝ => Real.exp (-(0:ℝ)^2 * t) / Real.sqrt t) (Ioi 0)) ∧
    (∀ a : ℝ, 0 < a →
      IntegrableOn (fun t : ℝ => Real.exp (-a^2 * t) / Real.sqrt t) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, Real.exp (-a^2 * t) / Real.sqrt t) = Real.sqrt Real.pi * a⁻¹) ∧
    (∀ {ι κ : Type*} (a : ι → ℝ) (b : κ → ℝ) (D : κ → ι → ℝ),
      (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) → ∀ j i,
      comm a b D j i = harmonic a b D j i +
        raw a b D j i / (a i * b j * (a i + b j))) ∧
    (∀ {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
      (a : ι → ℝ) (b : κ → ℝ) (D : κ → ι → ℝ) (α β M : ℝ),
      0 < α → 0 < β → 0 ≤ M →
      (∀ i, a i = 0 ∨ α ≤ a i) → (∀ j, b j = 0 ∨ β ≤ b j) →
      (∀ (s : Finset ι) (t : Finset κ),
        ‖(Matrix.of fun j : ↥t => fun i : ↥s => relative a b D j i)‖ ≤ M) →
      ∀ (s : Finset ι) (u : ι → ℝ),
        Summable (fun j : κ => (∑ i ∈ s, weighted a b D j i * u i) ^ 2) ∧
        (∑' j : κ, (∑ i ∈ s, weighted a b D j i * u i) ^ 2) ≤
          (M / (α + β)) ^ 2 * ∑ i ∈ s, (u i) ^ 2) := by
  sorry

end OMA.S_mo_371152

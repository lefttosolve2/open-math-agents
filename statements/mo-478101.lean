import Mathlib

/-!
# On mollifiers acting between $L^2$ and Sobolev spaces

Source: https://mathoverflow.net/questions/478101
Credit: @bufoproover

For a positive integer dimension $n$ and $k=1,2,3,\ldots$, let
$L_k=[-k,k]^n\cap 2^{-k}\mathbb Z^n$. Fix a real exponent $s>n/2$.
Let $S_k$ be the closed subspace of $H^s(\mathbb R^n)$ whose elements
have continuous representatives vanishing at every point of $L_k$.
These subspaces decrease to zero, and their orthogonal projections
converge strongly to zero in $H^s(\mathbb R^n)$.

The question, stated affirmatively, is whether there exist mollifiers
$J_k:L^2(\mathbb R^n)\to H^s(\mathbb R^n)$ such that the orthogonal
projections onto $J_k^{-1}(S_k)$ converge strongly to zero in $L^2$.
This means that for every fixed $f\in L^2$, the projection of $f$ onto
$J_k^{-1}(S_k)$ tends to zero in the $L^2$ norm.

The spaces and kernels are complex-valued, and integration uses Lebesgue
measure. The Bessel-potential space $H^s$ is represented by the graph
of $u\mapsto (1+\|\xi\|^2)^{s/2}\widehat u(\xi)$ in $L^2\times L^2$,
using the $L^2$ Fourier transform. The product norm restricted to this
graph is equivalent to the Sobolev norm in the stated range of $s$.
A continuous representative agrees almost everywhere with the first
coordinate of the graph element.

Each $J_k$ is convolution with a smooth compactly supported kernel
$\rho_k$, with continuous representative
$x\mapsto\int f(y)\rho_k(x-y)\,dy$. Weak convergence to the Dirac delta
at zero means that $\int\rho_k(x)\phi(x)\,dx$ tends to $\phi(0)$ for every
smooth compactly supported test function $\phi$. No positivity, symmetry,
or support-radius condition is imposed. The Lean index $j$ corresponds
to $k=j+1$.
-/

namespace OMA.S_mo_478101

open Filter MeasureTheory
open scoped ContDiff

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev L2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Eucl n))

def lattice (n k : ℕ) : Set (Eucl n) :=
  {x | (∀ i : Fin n, x i ∈ Set.Icc (-(k : ℝ)) (k : ℝ)) ∧
    ∃ z : Fin n → ℤ, ∀ i : Fin n, x i = ((2 : ℝ) ^ k)⁻¹ * (z i : ℝ)}

noncomputable def weightedFourier {n : ℕ} (s : ℝ) (u : L2 n) (ξ : Eucl n) : ℂ :=
  (Real.rpow (1 + ‖ξ‖ ^ 2) (s / 2) : ℂ) *
    (Lp.fourierTransformₗᵢ (Eucl n) ℂ u : L2 n) ξ

noncomputable def sobolevGraph (n : ℕ) (s : ℝ) : Set (L2 n × L2 n) :=
  {u | weightedFourier s u.1 =ᵐ[(volume : Measure (Eucl n))] (fun ξ => u.2 ξ)}

noncomputable def IsContinuousRepresentative {n : ℕ}
    (g : Eucl n → ℂ) (u : L2 n) : Prop :=
  Continuous g ∧ g =ᵐ[(volume : Measure (Eucl n))] (fun x => u x)

noncomputable def vanishingSpace (n : ℕ) (s : ℝ) (k : ℕ) : Set (L2 n × L2 n) :=
  {u | u ∈ sobolevGraph n s ∧
    ∃ g : Eucl n → ℂ, IsContinuousRepresentative g u.1 ∧
      ∀ x ∈ lattice n k, g x = 0}

noncomputable def mollify {n : ℕ} (ρ : Eucl n → ℂ) (f : L2 n) : Eucl n → ℂ :=
  MeasureTheory.convolution (fun y => f y) ρ (ContinuousLinearMap.mul ℂ ℂ) volume

noncomputable def project {n : ℕ} (K : Submodule ℂ (L2 n))
    (hK : IsClosed (K : Set (L2 n))) (f : L2 n) : L2 n := by
  letI : CompleteSpace ↥K := hK.completeSpace_coe
  exact K.starProjection f

theorem main :
    ∀ n : ℕ, 0 < n → ∀ s : ℝ, (n : ℝ) / 2 < s →
      ∃ (ρ : ℕ → Eucl n → ℂ) (J : ℕ → (L2 n →L[ℂ] (L2 n × L2 n)))
        (K : ℕ → Submodule ℂ (L2 n))
        (hK : ∀ j : ℕ, IsClosed (K j : Set (L2 n))),
        (∀ j : ℕ, ContDiff ℝ ∞ (ρ j) ∧ HasCompactSupport (ρ j)) ∧
        (∀ φ : Eucl n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Tendsto (fun j : ℕ => ∫ x, ρ j x * φ x) atTop (nhds (φ 0))) ∧
        (∀ (j : ℕ) (f : L2 n), J j f ∈ sobolevGraph n s ∧
          IsContinuousRepresentative (mollify (ρ j) f) (J j f).1) ∧
        (∀ (j : ℕ) (f : L2 n), f ∈ K j ↔ J j f ∈ vanishingSpace n s (j + 1)) ∧
        (∀ f : L2 n, Tendsto (fun j : ℕ => project (K j) (hK j) f) atTop (nhds 0)) := by
  sorry

end OMA.S_mo_478101

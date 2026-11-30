import Mathlib

/-!
# Lattice points near an algebraic arc

MathOverflow question 229298 asks whether the uniform Bombieri–Pila bound
remains valid for nearby points after adding a term of order radius times
arc length. Here the square has side N and the positive radius tends to zero.
Bivariate polynomials are represented as polynomials in y over ℝ[x].
https://mathoverflow.net/questions/229298
-/

namespace OMA.S_mo_229298

open Set Filter Polynomial
open scoped Topology

abbrev Plane := WithLp 2 (ℝ × ℝ)

def point (x y : ℝ) : Plane := WithLp.toLp 2 (x, y)

def HasDegree (P : Polynomial (Polynomial ℝ)) (d : ℕ) : Prop :=
  (∀ i, P.coeff i ≠ 0 → i + (P.coeff i).natDegree ≤ d) ∧
  ∃ i, P.coeff i ≠ 0 ∧ i + (P.coeff i).natDegree = d

noncomputable def nearby (N : ℕ) (δ : ℝ) (a b : ℝ) (γ : ℝ → Plane) :
    Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 0 N).product (Finset.Icc 0 N)).filter
    (fun p => ∃ t ∈ Icc a b, dist (point p.1 p.2) (γ t) ≤ δ)

theorem main :
    ∀ (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε →
    ∀ δ : ℕ → ℝ, (∀ n > 0, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 < N →
      ∀ (P : Polynomial (Polynomial ℝ)), Irreducible P → HasDegree P d →
      ∀ (a b : ℝ) (γ : ℝ → Plane), a < b → ContinuousOn γ (Icc a b) →
      InjOn γ (Icc a b) → BoundedVariationOn γ (Icc a b) →
      (∀ t ∈ Icc a b,
        (γ t).fst ∈ Icc 0 (N : ℝ) ∧ (γ t).snd ∈ Icc 0 (N : ℝ) ∧
          P.eval₂ (evalRingHom (γ t).fst) (γ t).snd = 0) →
      ((nearby N (δ N) a b γ).card : ℝ) ≤
        C * ((N : ℝ) ^ (1 / (d : ℝ) + ε) + δ N * (eVariationOn γ (Icc a b)).toReal) := by
  sorry

end OMA.S_mo_229298

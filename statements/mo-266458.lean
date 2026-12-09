import Mathlib

/-!
# Extension of Paley-Wiener-Schwartz theorem to vector-valued distributions

Source: https://mathoverflow.net/questions/266458
Credit: @SirMacke

Let `H₀, H₁` be complex Hilbert spaces. Vector-valued tempered distributions are
`𝓢'(ℝⁿ, H₀; H₁) := L(𝓢(ℝⁿ, H₀), H₁)` (Bergh–Löfström). A distribution in
`ℰ'(ℝⁿ, H₀; H₁) := L(ℰ(ℝⁿ, H₀), H₁)` is the same thing as an element of `𝓢'(ℝⁿ, H₀; H₁)`
with compact support (restriction to `𝓢 ⊆ ℰ` is injective with exactly this image), so we
state the theorem for `u : 𝓢(ℝⁿ, H₀) →L[ℂ] H₁` with `dsupport u ⊆ B[0,R]`.

The Fourier–Laplace transform of such `u` is `U(ζ) h = u(x ↦ e^{-i x·ζ} h)`; since `u` has
support in `B[0,R]`, this is `u φ` for any Schwartz `φ` that agrees with `x ↦ e^{-i x·ζ} h`
on a neighbourhood of `B[0,R]` (such `φ` exist, by a cutoff).

Conjectured theorem: an entire `U : ℂⁿ → L(H₀, H₁)` is the Fourier–Laplace transform of some
`u ∈ ℰ'(ℝⁿ, H₀; H₁)` with support in `B[0,R]` iff there are positive constants `c, N` with
`‖U ζ‖ ≤ c (1 + |ζ|)^N exp(R |Im ζ|)` for all `ζ ∈ ℂⁿ`.
-/

universe u

namespace OMA.S_mo_266458

open SchwartzMap Distribution Complex Filter Topology

theorem main : ∀ (n : ℕ) (H₀ H₁ : Type u)
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (U : EuclideanSpace ℂ (Fin n) → (H₀ →L[ℂ] H₁)), Differentiable ℂ U →
    ∀ R : ℝ, 0 < R →
    (∃ u : 𝓢(EuclideanSpace ℝ (Fin n), H₀) →L[ℂ] H₁,
        dsupport (⇑u) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∧
        ∀ (ζ : EuclideanSpace ℂ (Fin n)) (h : H₀) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H₀)),
          (∀ᶠ x in 𝓝ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R),
              φ x = cexp (-I * ∑ j, ((x j : ℝ) : ℂ) * ζ j) • h) →
          U ζ h = u φ) ↔
    ∃ c N : ℝ, 0 < c ∧ 0 < N ∧ ∀ ζ : EuclideanSpace ℂ (Fin n),
      ‖U ζ‖ ≤ c * (1 + ‖ζ‖) ^ N * Real.exp (R * Real.sqrt (∑ j, (ζ j).im ^ 2)) := by
  sorry

end OMA.S_mo_266458

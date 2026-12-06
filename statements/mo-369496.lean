import Mathlib

/-! # Uniformization theorem with boundary in the non-compact case
https://mathoverflow.net/questions/369496

Test the proposed theorem on the closed upper half-plane with interior metric the
pullback of the Euclidean metric under an arbitrary smooth interior diffeomorphism Q
(inverse R). In these global isothermal coordinates harmonicity is Euclidean
harmonicity. By the classification of automorphisms of the upper half-plane all
conformal equivalences are fractional linear in Q; we even allow conjugation
and arbitrary complex coefficients with nonzero determinant. The cross-multiplied
formula avoids division at poles.
-/
namespace OMA.S_mo_369496
open Set InnerProductSpace
open scoped ContDiff

def H : Set ℂ := {z | 0 < z.im}
abbrev B := {z : ℂ // 0 ≤ z.im}

theorem main : ∀ (Q R : ℂ → ℂ) (u : ℂ → ℝ), ContDiffOn ℝ ∞ Q H →
    ContDiffOn ℝ ∞ R H → MapsTo Q H H → MapsTo R H H → LeftInvOn R Q H →
    LeftInvOn Q R H → ContDiff ℝ ∞ u → HarmonicOnNhd (u ∘ R) H →
    (∀ z ∈ H, 0 < u z) → (∀ z : ℂ, z.im = 0 → u z = 0) →
    ∃ (F : B ≃ₜ B) (a b c d : ℂ) (k : Bool), a*d-b*c ≠ 0 ∧
      ∀ (z : B), 0 < z.1.im →
        let w := if k then Q z else (starRingEnd ℂ) (Q z)
        (F z).1 * (c*w+d) = a*w+b := by sorry
end OMA.S_mo_369496

import Mathlib

/-!
# a⁻¹b²a = b³ and a² = 1 imply b⁵ = 1

The question: if `G` is a group and `a, b ∈ G` with `a⁻¹ b² a = b³` and `a² = 1`, show that `b⁵ = 1`. Conjugation `φ` by `a` (with `a⁻¹ = a`) is an automorphism with `φ(b²) = b³` and `φ(b³) = b²`, so `b⁹ = φ(b²)³ = φ(b⁶) = φ(b³)² = b⁴`.

Source: https://math.stackexchange.com/questions/514018
-/

namespace OMA.S_mse_514018

theorem main : ∀ (G : Type*) [Group G] (a b : G), a⁻¹ * b ^ 2 * a = b ^ 3 → a ^ 2 = 1 → b ^ 5 = 1 := by
  sorry

end OMA.S_mse_514018

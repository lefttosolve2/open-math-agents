import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1.H1.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the quadratic base-change Artin formalism `L(E / K, s) = L(E / Q, s) * L(E ^ d / Q, s)`
for imaginary quadratic fields `K = Q(sqrt(d))` (`d < 0`) into three disjoint 2-adic
congruence regimes for `d`:
- `H1`: `d % 4 = 1` (unramified at 2 when `d` is squarefree).
- `H2`: `d % 4 = 3` (odd `d` congruent to 3 mod 4, wildly ramified at 2).
- `H3`: `d % 2 = 0` (even `d`, wildly ramified at 2).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1_H2_R2

open WeierstrassCurve NumberField IsDedekindDomain
open scoped NumberField Classical

/-- Quadratic base-change Artin formalism when `d % 4 = 1`. -/
def H1 : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (K : Type) [Field K] [NumberField K] [Algebra ℚ K] (d : ℤ),
  Module.finrank ℚ K = 2 → d < 0 → (∃ r : K, r ^ 2 = (d : K)) →
  d % 4 = 1 →
  ∀ L V : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
  HasseWeil.HasMeromorphicContinuation (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) V →
  HasseWeil.HasMeromorphicContinuation (E.baseChange K) (L * V)

/-- Quadratic base-change Artin formalism when `d % 4 = 3`. -/
def H2 : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (K : Type) [Field K] [NumberField K] [Algebra ℚ K] (d : ℤ),
  Module.finrank ℚ K = 2 → d < 0 → (∃ r : K, r ^ 2 = (d : K)) →
  d % 4 = 3 →
  ∀ L V : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
  HasseWeil.HasMeromorphicContinuation (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) V →
  HasseWeil.HasMeromorphicContinuation (E.baseChange K) (L * V)

/-- Quadratic base-change Artin formalism when `d % 2 = 0`. -/
def H3 : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (K : Type) [Field K] [NumberField K] [Algebra ℚ K] (d : ℤ),
  Module.finrank ℚ K = 2 → d < 0 → (∃ r : K, r ^ 2 = (d : K)) →
  d % 2 = 0 →
  ∀ L V : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
  HasseWeil.HasMeromorphicContinuation (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) V →
  HasseWeil.HasMeromorphicContinuation (E.baseChange K) (L * V)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 E _ K _ _ _ d hdim hd hr L V hL hV
  by_cases hm1 : d % 4 = 1
  · exact h1 E K d hdim hd hr hm1 L V hL hV
  · by_cases hm3 : d % 4 = 3
    · exact h2 E K d hdim hd hr hm3 L V hL hV
    · exact h3 E K d hdim hd hr (by omega) L V hL hV

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1_H2_R2

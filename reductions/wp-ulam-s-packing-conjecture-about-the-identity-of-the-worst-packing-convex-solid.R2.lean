import OMAStatements.S_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid

/-!
Reduction of `wp-ulam-s-packing-conjecture-about-the-identity-of-the-worst-packing-convex-solid`:
1. Unconditionally discharges the unit ball `K = Metric.closedBall 0 1`.
2. Splits all other 3D convex bodies into centrally symmetric convex bodies (`H1`) and
   non-centrally-symmetric convex bodies (`H2`).
-/

namespace OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R2

open OMA.S_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid

/-- Ulam's packing conjecture for centrally symmetric 3D convex bodies other than the unit ball. -/
def H1 : Prop :=
  ∀ K : Set E, IsCompact K → Convex ℝ K → (interior K).Nonempty →
    K ≠ Metric.closedBall (0 : E) 1 →
    (∃ c : E, ∀ x : E, c + x ∈ K ↔ c - x ∈ K) →
    packingDensity (Metric.closedBall (0 : E) 1) ≤ packingDensity K

/-- Ulam's packing conjecture for non-centrally-symmetric 3D convex bodies. -/
def H2 : Prop :=
  ∀ K : Set E, IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (¬ ∃ c : E, ∀ x : E, c + x ∈ K ↔ c - x ∈ K) →
    packingDensity (Metric.closedBall (0 : E) 1) ≤ packingDensity K

theorem main :
    H1 → H2 →
      type_of% @OMA.S_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid.main := by
  intro h1 h2 K hcomp hconv hint
  by_cases hball : K = Metric.closedBall (0 : E) 1
  · rw [hball]
  · by_cases hsym : ∃ c : E, ∀ x : E, c + x ∈ K ↔ c - x ∈ K
    · exact h1 K hcomp hconv hint hball hsym
    · exact h2 K hcomp hconv hint hsym

end OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R2

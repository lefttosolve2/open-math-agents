import OMAStatements.S_mo_344268
import Mathlib

namespace MO344268Aux

theorem aux (z₁ z₂ z : ℂ) (h1 : ‖z₁‖ < 1) (h2 : ‖z₂‖ < 1)
    (hz : z ∈ convexHull ℝ ({z₁, z₂, 1} : Set ℂ)) :
    ‖1 - z‖ / (1 - ‖z‖) ≤ max (‖1 - z₁‖ / (1 - ‖z₁‖)) (‖1 - z₂‖ / (1 - ‖z₂‖)) := by
  set c := max (‖1 - z₁‖ / (1 - ‖z₁‖)) (‖1 - z₂‖ / (1 - ‖z₂‖)) with hc
  have hc0 : 0 ≤ c := le_max_of_le_left (div_nonneg (norm_nonneg _) (by linarith))
  have hz1 : ‖1 - z₁‖ ≤ c * (1 - ‖z₁‖) := by
    have : ‖1 - z₁‖ / (1 - ‖z₁‖) ≤ c := le_max_left _ _
    rwa [div_le_iff₀ (by linarith)] at this
  have hz2 : ‖1 - z₂‖ ≤ c * (1 - ‖z₂‖) := by
    have : ‖1 - z₂‖ / (1 - ‖z₂‖) ≤ c := le_max_right _ _
    rwa [div_le_iff₀ (by linarith)] at this
  let S : Set ℂ := {w | ‖1 - w‖ + c * ‖w‖ ≤ c}
  have hS : Convex ℝ S := by
    have hf : ConvexOn ℝ Set.univ (fun w : ℂ => ‖1 - w‖ + c * ‖w‖) := by
      have a : ConvexOn ℝ Set.univ (fun w : ℂ => ‖1 - w‖) := by
        refine ⟨convex_univ, fun x _ y _ p q hp hq hpq => ?_⟩
        have e : (1:ℂ) - (p • x + q • y) = p • (1 - x) + q • (1 - y) := by
          obtain rfl : q = 1 - p := by linarith
          apply Complex.ext <;> simp <;> ring
        simp only [smul_eq_mul]
        rw [e]
        calc ‖p • (1 - x) + q • (1 - y)‖ ≤ ‖p • (1 - x)‖ + ‖q • (1 - y)‖ := norm_add_le _ _
          _ = p * ‖1 - x‖ + q * ‖1 - y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq]
      have b : ConvexOn ℝ Set.univ (fun w : ℂ => c * ‖w‖) :=
        (convexOn_univ_norm (E := ℂ)).smul hc0
      exact a.add b
    have := hf.convex_le c
    convert this using 1
    ext w; simp [S]
  have hsub : ({z₁, z₂, 1} : Set ℂ) ⊆ S := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · show ‖1 - w‖ + c * ‖w‖ ≤ c; linarith
    · show ‖1 - w‖ + c * ‖w‖ ≤ c; linarith
    · show ‖1 - (1 : ℂ)‖ + c * ‖(1 : ℂ)‖ ≤ c; simp
  have hzS : ‖1 - z‖ + c * ‖z‖ ≤ c := convexHull_min hsub hS hz
  by_cases hpos : 0 < 1 - ‖z‖
  · rw [div_le_iff₀ hpos]; linarith
  · have : ‖1 - z‖ ≤ 0 := by nlinarith [norm_nonneg z, norm_nonneg (1 - z)]
    have h0 : ‖1 - z‖ = 0 := le_antisymm this (norm_nonneg _)
    rw [h0]; simpa using hc0

end MO344268Aux

open OMA.S_mo_344268 in
theorem OMA.solution : type_of% @OMA.S_mo_344268.main := by
  intro z₁ z₂ z h1 h2 _ _ _ hz
  exact MO344268Aux.aux z₁ z₂ z h1 h2 hz

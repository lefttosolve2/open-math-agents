import OMAStatements.S_mo_350551
import Mathlib

open OMA.S_mo_350551 in
theorem OMA.solution : type_of% @OMA.S_mo_350551.main := by
  intro X _ _ a b hab u L hu
  have hmem : ∀ t : ℝ, clamp a b t ∈ Set.Icc a b := by
    intro t
    simp only [clamp, Set.mem_Icc]
    exact ⟨le_min hab (le_max_left a t), min_le_left _ _⟩
  have hfix : ∀ t ∈ Set.Icc a b, clamp a b t = t := by
    intro t ht
    simp only [clamp]
    rw [max_eq_right ht.1, min_eq_right ht.2]
  have hclamp : LipschitzWith 1 (clamp a b) := by
    have h1 : LipschitzWith 1 (fun t : ℝ => max a t) := LipschitzWith.id.const_max a
    exact h1.const_min b
  refine ⟨hclamp, hmem, hfix, ?_, ?_, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    calc dist (extension a b u x) (extension a b u y)
        ≤ L * dist (clamp a b x) (clamp a b y) := hu.dist_le_mul _ (hmem x) _ (hmem y)
      _ ≤ L * dist x y := by
        have h2 := hclamp.dist_le_mul x y
        simp only [NNReal.coe_one, one_mul] at h2
        exact mul_le_mul_of_nonneg_left h2 L.coe_nonneg
  · intro t ht
    show u (clamp a b t) = u t
    rw [hfix t ht]
  · intro v t
    rfl
  · intro c t
    rfl

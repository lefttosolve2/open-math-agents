import OMAStatements.S_mo_235845
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_235845.main := by
  intro α center radius hint hdist hiso r
  intro q β center'
  have hq : q = minpoly ℚ β := by
    have h1 := minpoly.add_algebraMap (A := ℚ) (B := ℂ) α r
    have h2 : algebraMap ℚ ℂ r = (r : ℂ) := rfl
    rw [h2] at h1
    exact h1.symm
  refine ⟨?_, hq, ?_, ?_, ?_⟩
  · have hα : α ∈ IntermediateField.adjoin ℚ ({α} : Set ℂ) :=
      IntermediateField.mem_adjoin_simple_self ℚ α
    have hr : (r : ℂ) ∈ IntermediateField.adjoin ℚ ({α} : Set ℂ) := by
      have h2 : algebraMap ℚ ℂ r = (r : ℂ) := rfl
      rw [← h2]
      exact IntermediateField.algebraMap_mem _ r
    exact add_mem hα hr
  · show ((minpoly ℚ α).comp (X - C r)).natDegree = (minpoly ℚ α).natDegree
    rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  · show dist (α + (r : ℂ)) (center + (r : ℂ)) < radius
    rw [dist_add_right]
    exact hdist
  · intro z hz hzq
    have hz' : dist (z - (r : ℂ)) center < radius := by
      have h1 : dist z (center + (r : ℂ)) = dist (z - (r : ℂ)) center := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        ring
      rw [← h1]
      exact hz
    have hroot : aeval (z - (r : ℂ)) (minpoly ℚ α) = 0 := by
      have h1 : aeval z ((minpoly ℚ α).comp (X - C r)) = 0 := hzq
      rw [aeval_comp] at h1
      have h2 : aeval z (X - C r : ℚ[X]) = z - (r : ℂ) := by
        simp
      rw [h2] at h1
      exact h1
    have h3 := hiso _ hz' hroot
    show z = α + (r : ℂ)
    rw [← h3]
    ring

import OMAStatements.S_mo_458927

namespace OMA.P_mo_458927

open OMA.S_mo_458927

/-- No vanishing stability modulus can control the distance between arbitrary solutions of two
differential inclusions: even for the constant compact convex inclusion `y'(t) ∈ [-1, 1]` with
initial set `{0}`, both `Y₁(t) = 0` and `Y₂(t) = t` solve the inclusion with zero Hausdorff
distance between right-hand sides and initial conditions, yet `dist (Y₁ 1) (Y₂ 1) = 1 > 0`. -/
theorem solution_main : type_of% @OMA.S_mo_458927.main := by
  rintro ⟨bound, h0, hbound⟩
  let b : ℝ → ℝ → Set ℝ := fun _ _ => Set.Icc (-1 : ℝ) 1
  let Y₀ : Set ℝ := {0}
  let Y₁ : ℝ → ℝ := fun _ => 0
  let Y₂ : ℝ → ℝ := fun t => t
  have hS₁ : Solves b Y₀ Y₁ := by
    refine ⟨rfl, fun t _ => ⟨differentiableAt_const _, ?_⟩⟩
    simp [b, Y₁]
  have hS₂ : Solves b Y₀ Y₂ := by
    refine ⟨rfl, fun t _ => ⟨differentiableAt_id, ?_⟩⟩
    simp [b, Y₂]
  have hdist : dist (Y₁ 1) (Y₂ 1) ≤
      bound 1 0 (Metric.hausdorffDist Y₀ Y₀) (dist (Y₁ 0) (Y₂ 0)) :=
    hbound b b Y₀ Y₀ Y₁ Y₂ hS₁ hS₂ 1 0 zero_le_one le_rfl
      (fun _ _ => by simp [Metric.hausdorffDist_self_zero])
  simp only [Metric.hausdorffDist_self_zero, Y₁, Y₂, dist_self, h0 1 zero_le_one] at hdist
  norm_num [Real.dist_eq] at hdist

end OMA.P_mo_458927

theorem OMA.solution : type_of% @OMA.S_mo_458927.main :=
  OMA.P_mo_458927.solution_main

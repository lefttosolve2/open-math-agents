import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R1

-- Step wp-quantum-unique-ergodicity-conjecture.R1.H2: hypothesis H2 of reduction wp-quantum-unique-ergodicity-conjecture.R1
-- Credit: @StevenPatrickFlynn
-- H2 := ∀ (d e : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]       [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]       (embed : M → Ambient e),       IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →     ∀ a : M → ℝ, Continuous a → ∀ ε : ℝ, 0 < ε →       ∃ b : M → ℝ, ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ b ∧ ∀ x, |a x - b x| < ε

open Manifold OMA.S_wp_quantum_unique_ergodicity_conjecture
open scoped ContDiff Manifold

-- Smooth partitions of unity glue the locally good constants a x into one smooth function
-- that stays within ε of a everywhere.
theorem OMA.solution : OMA.R_wp_quantum_unique_ergodicity_conjecture_R1.H2 := by
  intro d e M _ _ _ _ _ _ _ a ha ε hε
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, Coordinates d)
    (n := ⊤) (t := fun x => Metric.ball (a x) ε) (fun _ => convex_ball _ _) fun x => ⟨a x, by
      filter_upwards [ha.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (a x) hε)]
        with y hy
      simp only [Set.mem_preimage, Metric.mem_ball] at hy ⊢
      rwa [dist_comm]⟩
  refine ⟨g, g.contMDiff, fun x => ?_⟩
  have h := hg x
  rw [Metric.mem_ball, Real.dist_eq] at h
  rwa [abs_sub_comm]


import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1

-- Step NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H1.R1.H1: hypothesis H1 of reduction NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H1.R1
-- Credit: @ryanchard

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian ENNReal

namespace OMA.NS_R3_R1_H1_R1_H1

theorem zero_sol :
    ∃ v p, NavierStokesExistenceAndSmoothnessRn 1 (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) 0 v p := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, ?_⟩
  refine
    { navier_stokes := ?_, div_free := ?_, initial_condition := ?_, velocity_smooth := ?_,
      pressure_smooth := ?_, integrable := ?_, globally_bounded_energy := ?_ }
  · intro x t _
    simp
  · intro x t _
    exact divergence_zero x
  · intro x
    rfl
  · exact contDiffOn_const
  · exact contDiffOn_const
  · intro t _
    simp
  · exact ⟨1, fun t _ => by simp⟩

theorem exists_k (T T' : ℝ) (hT' : T' < T) :
    ∃ k : ℕ, T' ≤ T * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (T / (T - T'))
  have hpos : (0 : ℝ) < T - T' := by linarith
  have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  refine ⟨k, ?_⟩
  rw [le_div_iff₀ h2]
  have h3 : T < (k : ℝ) * (T - T') := by rwa [div_lt_iff₀ hpos] at hk
  nlinarith

end OMA.NS_R3_R1_H1_R1_H1

open OMA.NS_R3_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1.H1 := by
  intro h u₀ hu
  by_cases hz : ∃ x, u₀ x ≠ 0
  · rcases h u₀ hu hz with h1 | ⟨T, hT, v, p, ⟨hns, hdiv, hinit, hv, hp, hb⟩, hblow⟩
    · exact Or.inl h1
    · right
      refine ⟨T, hT, v, p, ⟨hns, hdiv, hinit, hv, hp, ?_⟩, ?_⟩
      · intro m T' hT'
        obtain ⟨k, hk⟩ := exists_k T T' hT'
        obtain ⟨C, hC⟩ := hb m k
        refine ⟨C, fun t ht => ?_⟩
        rw [ENNReal.ofReal_natCast]
        exact hC t ⟨ht.1, ht.2.trans hk⟩
      · intro M
        obtain ⟨x, t, ht, h'⟩ := hblow (⌈M⌉₊)
        exact ⟨x, t, ht, lt_of_le_of_lt (Nat.le_ceil M) h'⟩
  · push_neg at hz
    have h0 : u₀ = 0 := funext hz
    subst h0
    exact Or.inl zero_sol

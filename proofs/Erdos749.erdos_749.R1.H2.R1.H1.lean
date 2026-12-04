import OMAReductions.R_Erdos749_erdos_749_R1_H2_R1

open Filter Set Pointwise AdditiveCombinatorics Asymptotics
open scoped Classical

theorem OMA.solution : OMA.R_Erdos749_erdos_749_R1_H2_R1.H1 := by
  intro h k hk
  by_cases hk2 : 2 ≤ k
  · obtain ⟨A, C, N0, hrep, hcard⟩ := h k hk2
    refine ⟨A, C, N0, hrep, fun N hN => ?_⟩
    have hnat : (((k - 1) * N : ℕ) : ℝ) ≤
        ((k * ((Finset.range N).filter (fun n => n ∈ A + A)).card : ℕ) : ℝ) := by
      exact_mod_cast hcard N hN
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, Nat.cast_mul] at hnat
    have hdiv : (1 - 1 / (k : ℝ)) * (N : ℝ) = (((k : ℝ) - 1) * (N : ℝ)) / (k : ℝ) := by
      field_simp
    rw [hdiv, div_le_iff₀ hk_pos]
    linarith
  · have hk1 : k = 1 := by omega
    subst hk1
    obtain ⟨A, C, N0, hrep, _⟩ := h 2 (by omega)
    refine ⟨A, C, N0, hrep, fun N _ => ?_⟩
    simp

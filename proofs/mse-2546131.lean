import OMAStatements.S_mse_2546131
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2546131.main := by
  intro n H hA hodd
  obtain ⟨τ, hτ, hs⟩ := hodd
  rw [eq_top_iff]
  intro σ _
  by_cases h : Equiv.Perm.sign σ = 1
  · exact hA ((Equiv.Perm.mem_alternatingGroup).2 h)
  · have h2 : Equiv.Perm.sign σ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h' | h'
      · exact absurd h' h
      · exact h'
    have h3 : σ * τ ∈ alternatingGroup (Fin n) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, h2, hs]
      norm_num
    have h4 := H.mul_mem (hA h3) (H.inv_mem hτ)
    simpa using h4

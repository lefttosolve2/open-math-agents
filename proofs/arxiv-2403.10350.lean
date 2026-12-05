import OMAStatements.S_arxiv_2403_10350
import Mathlib

open OMA.S_arxiv_2403_10350

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_10350.main) := by
  intro h
  have hcone : IsCone {x : Fin 3 → ℝ | 0 < x 0} := by
    refine ⟨by simp, ?_⟩
    intro x hx r hr
    have hx' : 0 < x 0 := hx
    show 0 < r * x 0
    exact mul_pos hr hx'
  obtain ⟨C, hC, hn⟩ := h 3 le_rfl {x | 0 < x 0} {x | 0 < x 0} hcone hcone (by
    intro x hx hx2
    have hx' : 0 < x 0 := hx
    have hx2' : 0 < -x 0 := hx2
    linarith)
  obtain ⟨s, hs, -⟩ := hn ![2, 0, 0]
  have hinf : (s : Set (Fin 3 → ℤ)).Infinite := by
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℤ => ![1, m, 0])
    · intro a b hab
      have := congrFun hab 1
      simpa using this
    · intro m
      rw [Finset.mem_coe, hs]
      simp [latticeVector]
  exact hinf s.finite_toSet

import OMAStatements.S_mo_326146
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_326146.main := by
  intro n p hn
  let M : Matrix (Fin n) (Fin 10) ℂ := fun i j => OMA.S_mo_326146.monomials (p i) j
  have hlt : Module.finrank ℂ (Fin n → ℂ) < Module.finrank ℂ (Fin 10 → ℂ) := by
    simp only [Module.finrank_fin_fun]; omega
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) hlt)
  refine ⟨c, hc0, fun i => ?_⟩
  have h := congrFun (LinearMap.mem_ker.mp hc) i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

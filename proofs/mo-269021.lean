import OMAStatements.S_mo_269021
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_269021.main := by
  refine ⟨fun x y => by simp only [OMA.S_mo_269021.rot]; ring, ?_⟩
  intro k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨?_, by ring, ?_⟩
  · simp only [OMA.S_mo_269021.rot, Prod.mk.injEq]
    constructor <;> ring
  · intro h
    simp only [Prod.mk.injEq] at h
    linarith [h.2]

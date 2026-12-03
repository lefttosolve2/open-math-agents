import OMAStatements.S_mo_269021
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_269021.main := by
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [OMA.S_mo_269021.rot]
    ring
  · intro k hk
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    refine ⟨?_, ?_, ?_⟩
    · simp only [OMA.S_mo_269021.rot, Prod.mk.injEq]
      constructor <;> ring
    · ring
    · intro h
      have h2 := congrArg Prod.snd h
      simp only at h2
      linarith

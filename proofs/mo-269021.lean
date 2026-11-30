import OMAStatements.S_mo_269021
import Mathlib

open OMA.S_mo_269021

theorem OMA.solution : type_of% @OMA.S_mo_269021.main := by
  refine ⟨fun x y => by simp only [rot]; ring, fun k hk => ⟨?_, by ring, ?_⟩⟩
  · simp only [rot, Prod.mk.injEq]
    constructor <;> ring
  · intro h
    have h2 := congrArg Prod.snd h
    simp only at h2
    have : (0:ℝ) < k := by exact_mod_cast hk
    linarith

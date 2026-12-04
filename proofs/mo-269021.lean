import OMAStatements.S_mo_269021
import Mathlib

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_269021.main := by
  constructor
  · intro x y
    unfold OMA.S_mo_269021.rot
    dsimp
    ring
  · intro k hk
    refine ⟨?_, ?_, ?_⟩
    · unfold OMA.S_mo_269021.rot
      norm_num
      congr 1 <;> push_cast <;> ring
      exact ⟨trivial, trivial⟩
    · push_cast
      ring
    · intro h
      have h₁ := congrArg Prod.fst h
      norm_num at h₁
      grind

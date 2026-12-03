import OMAStatements.S_mo_269021

open OMA.S_mo_269021

theorem OMA.solution : type_of% @OMA.S_mo_269021.main := by
  constructor
  · intro x y
    unfold rot
    dsimp only
    ring
  · intro k hk
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    refine ⟨?_, ?_, ?_⟩
    · unfold rot
      ext <;> dsimp only <;> ring
    · ring
    · intro h
      have h1 := congrArg Prod.fst h
      dsimp only at h1
      linarith [show (0 : ℝ) < (k : ℝ) by exact_mod_cast hk]

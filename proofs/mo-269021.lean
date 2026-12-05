import OMAStatements.S_mo_269021

open OMA.S_mo_269021

theorem OMA.solution : type_of% @OMA.S_mo_269021.main := by
  constructor
  · intro x y
    dsimp only [rot]
    ring
  · intro k hk
    refine ⟨?_, by ring, ?_⟩
    · apply Prod.ext <;> dsimp only [rot] <;> ring
    · intro he
      have hz : (4 : ℝ) * (k : ℝ) = 0 := congrArg Prod.snd he
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      linarith

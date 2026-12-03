import OMAStatements.S_mo_269021

open OMA.S_mo_269021

theorem OMA.solution : type_of% @OMA.S_mo_269021.main := by
  constructor
  · intro x y
    unfold rot
    change ((3 * x - 4 * y) / 5) ^ 2 + ((4 * x + 3 * y) / 5) ^ 2 = _
    ring
  · intro k hk
    refine ⟨?_, by ring, ?_⟩
    · unfold rot
      congr 1 <;> ring
    · intro he
      have hy : 4 * (k : ℝ) = 0 := congrArg Prod.snd he
      have hp : 0 < (k : ℝ) := by exact_mod_cast hk
      linarith

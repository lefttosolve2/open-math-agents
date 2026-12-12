import OMAStatements.S_mo_217567

open OMA.S_mo_217567

theorem OMA.solution : type_of% @OMA.S_mo_217567.main := by
  intro x h₀ h₁
  have hx : x ≠ 0 := ne_of_gt h₀
  have h1x : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr h₁)
  dsimp [g]
  constructor
  · congr 1 <;> ring
  · field_simp [hx, h1x]
    ring

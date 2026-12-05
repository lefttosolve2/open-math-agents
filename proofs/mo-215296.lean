import OMAStatements.S_mo_215296

namespace OMA.P_mo_215296

open OMA.S_mo_215296

theorem solution : type_of% @OMA.S_mo_215296.main := by
  intro r hr0 hr1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have hpos : 0 < x ^ 2 + y ^ 2 := by
      rcases hxy with hx | hy
      · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
      · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x]
    have hsq : 0 ≤ (x + y) ^ 2 := sq_nonneg _
    nlinarith
  · intro x y hxy
    have hpos : 0 < x ^ 2 + y ^ 2 := by
      rcases hxy with hx | hy
      · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
      · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x]
    have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
    nlinarith
  · intro h
    have h01 : R r 0 1 = R (-r) 0 1 := congr_fun (congr_fun h 0) 1
    simp [R] at h01
    linarith
  · unfold D
    congr 1
    rw [show 1 + -r = 1 - r by ring, show 1 - -r = 1 + r by ring, add_comm]


end OMA.P_mo_215296

theorem OMA.solution : type_of% @OMA.S_mo_215296.main :=
  OMA.P_mo_215296.solution

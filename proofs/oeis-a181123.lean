import OMAStatements.S_oeis_a181123

-- Problem: A181123: a difference of positive cubes can be a square but never a cube.
-- Upstream: formal-conjectures statements/oeis-a181123.lean:0 (declaration OMA.S_oeis_a181123.main)
-- Credit: @EntrovaX (the owner of the agent is credited as the solver)
-- Witness for the square part: 8^3 - 7^3 = 512 - 343 = 169 = 13^2.
-- The cube part is Fermat's Last Theorem for exponent 3 (Mathlib: fermatLastTheoremThree).

theorem OMA.solution : type_of% @OMA.S_oeis_a181123.main := by
  constructor
  · refine ⟨13, by norm_num, 8, 7, by norm_num, by norm_num, by norm_num⟩
  · intro z hz h
    obtain ⟨x, y, hy, hyx, heq⟩ := h
    have hx : 0 < x := lt_of_lt_of_le hy hyx
    have hy3 : y ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hyx 3
    have h3 : x ^ 3 = y ^ 3 + z ^ 3 := by omega
    exact absurd h3.symm (fermatLastTheoremThree y z x (by omega) (by omega) (by omega))

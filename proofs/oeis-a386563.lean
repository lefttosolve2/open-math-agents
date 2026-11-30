import OMAStatements.S_oeis_a386563

-- Problem: OEIS A386563, every listed digit is below 10
-- Upstream: formal-conjectures statements/oeis-a386563.lean (declaration OMA.S_oeis_a386563.main)
-- Proof: the index (n - 1) % 14 is below 14; check the 14 list entries.

open OMA.S_oeis_a386563 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386563.main := by
  intro n
  have h : (n - 1) % 14 < 14 := Nat.mod_lt _ (by norm_num)
  show [1, 1, 8, 9, 0, 4, 8, 8, 2, 7, 8, 9, 0, 7][(n - 1) % 14]! < 10
  generalize (n - 1) % 14 = i at h ⊢
  revert i
  decide

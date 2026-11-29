import OMAStatements.S_oeis_a295607

open OMA.S_oeis_a295607

theorem OMA.solution : type_of% @OMA.S_oeis_a295607.main := by
  refine ⟨2, by decide, ?_⟩
  rintro ⟨n, ⟨hn, ⟨j, hj⟩, _, _⟩, hd⟩
  have hlog : 0 < n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).2 (by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlog)
  have hle := Nat.log2_self_le (by omega : n ≠ 0)
  rw [hk, pow_succ] at hd hle
  omega

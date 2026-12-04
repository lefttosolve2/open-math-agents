import OMAReductions.R_oeis_a077391_R1

-- Step oeis-a077391.R1.H3: hypothesis H3 of reduction oeis-a077391.R1
-- Credit: @ehsanmok

open OMA.S_oeis_a077391

theorem OMA.solution : OMA.R_oeis_a077391_R1.H3 := by
  intro n ⟨k, hk, hg⟩
  unfold a
  cases h : (List.range (9 * 10 ^ (n - 1))).find? (fun k => goodF n n (10 ^ (n - 1) + k)) with
  | none =>
    exfalso
    rw [List.find?_eq_none] at h
    exact absurd hg (by simpa using h k (List.mem_range.mpr hk))
  | some j =>
    simp only [Option.elim]
    have : 0 < 10 ^ (n - 1) := Nat.pow_pos (by norm_num)
    omega

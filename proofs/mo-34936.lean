import OMAStatements.S_mo_34936

open OMA.S_mo_34936 in
theorem OMA.solution : type_of% @OMA.S_mo_34936.main := by
  intro K _ _ d ⟨n, hn, h⟩
  obtain ⟨l, hl, hsum⟩ := h 1
  have h0 : (l.map fun w : (Σ k : ℕ, Word K n k) => w.2.value).sum.trace = 0 := by
    rw [Matrix.trace_list_sum, List.map_map]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨⟨k, w⟩, hw, rfl⟩ := List.mem_map.1 hx
    cases w with
    | leaf => exact absurd (hl _ hw).1 (by simp)
    | bracket u v => simp [Word.value, Matrix.trace_mul_comm u.value]
  rw [hsum, Matrix.trace_one] at h0
  simp at h0
  omega

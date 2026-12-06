import OMAStatements.S_oeis_a213510

open OMA.S_oeis_a213510

-- Invariant: depth i = e+1 with 3^e ≤ 2i+1 and 2i+3 ≤ 3^(e+1); this pins down the ceiling log.
theorem B : ∀ i, ∃ e, inclusiveDepth i = e+1 ∧ 3+2*i ≤ 3^(e+1) ∧ 3^e ≤ 2*i+1
  | 0 => ⟨0, by simp [inclusiveDepth]⟩
  | i+1 => let ⟨e, h, k⟩ := B (i/3); ⟨e+1, by rw [inclusiveDepth, h], by ring_nf at *; omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a213510.main := fun n _ =>
  Finset.sum_congr rfl fun i _ => let ⟨e, h, k, l⟩ := B i
    h ▸ le_antisymm ((Nat.lt_clog_iff_pow_lt (by omega)).2 (by omega)) (Nat.clog_le_of_le_pow k)

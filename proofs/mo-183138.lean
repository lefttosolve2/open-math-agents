import OMAStatements.S_mo_183138

theorem OMA.solution : type_of% @OMA.S_mo_183138.main := by
  intro s hs h0 hanti n
  rw [le_div_iff₀ (by positivity)]
  have h1 : ∑ k ∈ Finset.range (n+1), s n ≤ ∑ k ∈ Finset.range (n+1), s k :=
    Finset.sum_le_sum (fun k hk => hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have h2 : ∑ k ∈ Finset.range (n+1), s k ≤ ∑' k, s k := hs.sum_le_tsum _ (fun k _ => h0 k)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  push_cast at h1
  linarith

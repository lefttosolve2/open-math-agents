import OMAStatements.S_mo_183138

namespace OMA.P_mo_183138

theorem solution : type_of% @OMA.S_mo_183138.main := by
  intro s hs hnn hant n
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hpos]
  have h1 : s n * ((n : ℝ) + 1) = ∑ _k ∈ Finset.range (n + 1), s n := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have h2 : ∑ _k ∈ Finset.range (n + 1), s n ≤ ∑ k ∈ Finset.range (n + 1), s k :=
    Finset.sum_le_sum fun k hk => hant (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have h3 : ∑ k ∈ Finset.range (n + 1), s k ≤ ∑' k, s k :=
    hs.sum_le_tsum (Finset.range (n + 1)) (fun k _ => hnn k)
  linarith

end OMA.P_mo_183138

theorem OMA.solution : type_of% @OMA.S_mo_183138.main :=
  OMA.P_mo_183138.solution

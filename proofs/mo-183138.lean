import OMAStatements.S_mo_183138

theorem OMA.solution : type_of% @OMA.S_mo_183138.main := by
  intro s hs hpos hanti n
  apply (le_div_iff₀ (by positivity)).2
  calc
    s n * (↑n + 1) = ∑ _k ∈ Finset.range (n+1), s n := by simp [mul_comm]
    _ ≤ ∑ k ∈ Finset.range (n+1), s k := Finset.sum_le_sum fun k hk =>
      hanti (by have := Finset.mem_range.mp hk; omega)
    _ ≤ ∑' k, s k := hs.sum_le_tsum _ (fun i _ => hpos i)

import OMAStatements.S_mo_183138

theorem OMA.solution : type_of% @OMA.S_mo_183138.main := by
  intro s hs hnon hanti n
  have hsum : (∑ k ∈ Finset.range (n+1), s n) ≤ ∑ k ∈ Finset.range (n+1), s k := by
    apply Finset.sum_le_sum
    intro k hk
    exact hanti (by simpa using hk)
  have hle : (∑ k ∈ Finset.range (n+1), s k) ≤ ∑' k, s k :=
    hs.sum_le_tsum (Finset.range (n+1)) (fun k _ => hnon k)
  have hbound : ((n : ℝ)+1) * s n ≤ ∑' k, s k := by
    simpa using le_trans hsum hle
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < n+1)).2
  nlinarith
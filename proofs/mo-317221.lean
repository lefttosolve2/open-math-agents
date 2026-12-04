import OMAStatements.S_mo_317221

-- Credit: @Oceanswave

/-- Since `s 0 = 0 ≤ L` and `L < s n`, the crossing index `n` must be `m + 1` for some `m < n`.
Then `s m ≤ L` and `s (m + 1) ≤ s m + 1 ≤ L + 1`, which together with `L < s (m + 1)` forces
`s (m + 1) = L + 1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_317221.main := by
  intro s L n hL h0 hstep hprev hcross
  cases n with
  | zero =>
    omega
  | succ m =>
    have hm : s m ≤ L := hprev m (by omega)
    have hstepm : s (m + 1) ≤ s m + 1 := hstep m
    omega

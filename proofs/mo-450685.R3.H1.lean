import OMAReductions.R_mo_450685_R3

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_450685_R3.H1 := by
  intro n hn hsq hfour
  obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq _).mp hsq
  obtain ⟨y, hy⟩ := (isSquare_iff_exists_sq _).mp hfour
  have hx2 : 2 ≤ x := by
    by_contra! h
    interval_cases x <;> simp_all
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = k + 2 := ⟨x - 2, by omega⟩
  -- The two bounds are squares of consecutive natural numbers.
  have hlow : (2 * k + 3) ^ 2 < y ^ 2 := by
    nlinarith only [hx, hy, Nat.zero_le k]
  have hhigh : y ^ 2 < (2 * k + 4) ^ 2 := by nlinarith only [hx, hy]
  have hs : StrictMono (fun z : ℕ => z ^ 2) := Nat.pow_left_strictMono (by decide)
  have hlo : 2 * k + 3 < y := hs.lt_iff_lt.mp hlow
  have hhi : y < 2 * k + 4 := hs.lt_iff_lt.mp hhigh
  omega

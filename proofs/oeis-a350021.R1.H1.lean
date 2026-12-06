import OMAReductions.R_oeis_a350021_R1

/-!
A finite check by kernel evaluation: for each `1 ≤ n ≤ 250` there are `w < 4`, `y ≤ 9`, `z < 9`, `k < 4` with
`w^4 + (y + 2^k)^2 + y^2 + z^2 = n`; take `x = y + 2^k`.
-/

theorem OMA.solution : OMA.R_oeis_a350021_R1.H1 := fun n a b =>
  have h : ∀ n ≤ 250, 0 < n → ∃ w < 4, ∃ y ≤ 9, ∃ z < 9, ∃ k < 4, w ^ 4 + (y + 2 ^ k) ^ 2 + y ^ 2 + z ^ 2 = n := by
    decide +kernel
  let ⟨w, _, y, _, z, _, k, _, e⟩ := h n b a
  ⟨w, _, y, z, k, rfl, e⟩

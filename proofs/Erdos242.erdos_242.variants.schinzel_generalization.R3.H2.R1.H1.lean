import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R3_H2_R1.H1 := by
  intro p hp hp2 h8
  have hodd := hp.eq_two_or_odd
  by_cases h : p % 4 = 3
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = 4*k + 3 := ⟨p / 4, by omega⟩
    let x := k + 1
    let n := (4*k + 3)*x
    have hxn : x < n := by unfold n x; nlinarith
    have hn : 2 ≤ n := by unfold x at hxn; omega
    refine ⟨x, n + 1, n*(n + 1), by unfold x; omega, by omega, by nlinarith, ?_⟩
    unfold n x
    push_cast
    field_simp
    <;> ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = 8*k + 5 := ⟨p / 8, by omega⟩
    let y := (8*k + 5)*(k + 1)
    have hy : 2*(k + 1) < y := by unfold y; nlinarith
    refine ⟨2*(k + 1), y, 2*y, by omega, hy, by omega, ?_⟩
    unfold y
    push_cast
    field_simp
    <;> ring

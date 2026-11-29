import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1

/-!
# Proof of `OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1.H1`

Converts any solution `y ^ 2 = 4 * n! + 1` (with `n ≥ 2`) into a consecutive
product factorization `n! = a * (a + 1)` with `y = 2 * a + 1`, giving
`Erdos393.f n = 1` via `Nat.sInf_le` and `Erdos393.one_le_f`.
-/

theorem OMA.solution : OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1.H1 := by
  intro hH2
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, y, hy⟩ := hH2 (max (N + 1) 2)
  have hnN : N < n := by
    have : N + 1 ≤ n := le_trans (le_max_left _ _) hn
    omega
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  refine ⟨n, ?_, hnN⟩
  show Erdos393.f n = 1
  have hy_odd : Odd y := by
    rcases Nat.even_or_odd y with ⟨m, rfl⟩ | hodd
    · exfalso
      have : (m + m) ^ 2 = 4 * (m * m) := by ring
      omega
    · exact hodd
  obtain ⟨a, rfl⟩ := hy_odd
  have hprod : a * (a + 1) = n.factorial := by
    have : (2 * a + 1) ^ 2 = 4 * (a * (a + 1)) + 1 := by ring
    omega
  apply le_antisymm
  · refine Nat.sInf_le ⟨le_rfl, a, {a, a + 1}, ?_, by simp, by simp, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Icc]
      omega
    · rw [Finset.prod_pair (by omega : a ≠ a + 1)]
      exact hprod
  · exact Erdos393.one_le_f n hn2

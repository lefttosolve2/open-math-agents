import OMAStatements.S_mo_466405

open OMA.S_mo_466405

theorem OMA.solution : type_of% @OMA.S_mo_466405.main := by
  have hall : ∀ {n : ℕ} (L : Fin n → ℝ), 0 < ∑ i, L i → ky L = (n : ℝ) := by
    intro n L hL
    have hmem : (n : ℝ) ∈ {d : ℝ | d ∈ Set.Icc 0 (n : ℝ) ∧
        0 ≤ ∑ i, min 1 (max 0 (d - (i.val : ℝ))) * L i} := by
      refine ⟨⟨Nat.cast_nonneg n, le_rfl⟩, ?_⟩
      have heq : (∑ i, min 1 (max 0 ((n : ℝ) - (i.val : ℝ))) * L i) =
          ∑ i, L i := by
        apply Finset.sum_congr rfl
        intro i _
        have hnat : i.val + 1 ≤ n := i.isLt
        have hcast : (i.val : ℝ) + 1 ≤ (n : ℝ) := by
          exact_mod_cast hnat
        have hge : (1 : ℝ) ≤ (n : ℝ) - (i.val : ℝ) := by
          linarith
        rw [max_eq_right (by linarith), min_eq_left hge, one_mul]
      rw [heq]
      exact hL.le
    unfold ky
    apply le_antisymm
    · exact csSup_le ⟨_, hmem⟩ (fun _ hb => hb.1.2)
    · exact le_csSup ⟨(n : ℝ), fun _ hb => hb.1.2⟩ hmem
  refine ⟨hall, ?_⟩
  intro L hL
  have hsum : 0 < ∑ i, L i := by
    simpa using hL
  simpa using hall L hsum

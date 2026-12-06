import OMAReductions.R_Erdos1065_erdos_1065_parts_i_R2

-- Step Erdos1065.erdos_1065.parts.i.R2.H3
/-! Pure iteration: from the seed, the strict extension yields for every bound `a` a member `≥ a`,
so the set is not bounded above, hence infinite. -/

theorem OMA.solution : OMA.R_Erdos1065_erdos_1065_parts_i_R2.H3 := by
  have gen : ∀ S : Set ℕ, (∃ n, n ∈ S) → (∀ n, n ∈ S → ∃ n', n' ∈ S ∧ n < n') → S.Infinite := by
    intro S hseed hamp
    obtain ⟨n0, h0⟩ := hseed
    have key : ∀ a : ℕ, ∃ b, b ∈ S ∧ a ≤ b := by
      intro a
      induction a with
      | zero => exact ⟨n0, h0, Nat.zero_le _⟩
      | succ a ih =>
        obtain ⟨b, hb, hab⟩ := ih
        obtain ⟨m, hm, hbm⟩ := hamp b hb
        exact ⟨m, hm, by omega⟩
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨b, hb, hBb⟩ := key (B + 1)
    have := hB hb
    omega
  intro h1 h2
  exact gen _ h1 h2

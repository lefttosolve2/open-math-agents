import OMAStatements.S_mo_439675

open OMA.S_mo_439675

theorem OMA.solution : type_of% @OMA.S_mo_439675.main := by
  let S : Finset ℕ := {6, 10, 12, 15}
  change S ⊆ Finset.Icc 1 15 ∧ CoprimeFree S ∧
    (∀ x ∈ Finset.Icc 1 15, x ∉ S → ¬ CoprimeFree (insert x S)) ∧
    (∀ p : ℕ, p.Prime → p ≤ 15 → S ≠ (Finset.Icc 1 15).filter (fun m => p ∣ m))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [S] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  · intro i hi j hj
    simp [S] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl <;> decide
  · intro x hx hxS h
    have ⟨hl, hu⟩ := Finset.mem_Icc.mp hx
    have hw : ∃ y ∈ S, Nat.gcd x y = 1 := by
      interval_cases x <;> first | (exfalso; exact hxS (by decide)) |
        exact ⟨6, by decide, by decide⟩ |
        exact ⟨10, by decide, by decide⟩ |
        exact ⟨15, by decide, by decide⟩
    obtain ⟨y, hy, hg⟩ := hw
    exact h x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy)
      (fun e => hxS (e ▸ hy)) hg
  · intro p hp hle hEq
    have hpS : p ∈ S := by
      rw [hEq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hle⟩, dvd_rfl⟩
    simp [S] at hpS
    rcases hpS with rfl | rfl | rfl | rfl <;> exact (by decide : ¬ Nat.Prime _) hp

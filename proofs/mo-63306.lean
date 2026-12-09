import OMAStatements.S_mo_63306

open OMA.S_mo_63306

theorem OMA.solution : type_of% @OMA.S_mo_63306.main := by
  intro W Y S R _ _ _ _ _ _ p hp hn k ε y₀ hm _ _ ext strong t
  let q : W → ℝ := fun w => ∑ y, p w y
  have hq0 : ∀ w, 0 ≤ q w := by
    intro w
    dsimp [q]
    exact Finset.sum_nonneg (fun y _ => hp w y)
  have hq1 : (∑ w, q w) = 1 := by
    simpa [q] using hn
  have hqle : ∀ w, q w ≤ (2 : ℝ) ^ (-k) := by
    intro w
    simpa [q] using hm.1 w
  have hstrong := strong q hq0 hq1 hqle t
  have hsum :
      (∑ s, ∑ y, ∑ w, if t s (ext w s) then p w y else 0)
        = (∑ s, ∑ w, if t s (ext w s) then (∑ y, p w y) else 0) := by
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : t s (ext w s)
    · simp [h]
    · simp [h]
  rw [hsum]
  simpa [q] using hstrong

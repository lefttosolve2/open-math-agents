import OMAStatements.S_mo_212890

open OMA.S_mo_212890

theorem OMA.solution : type_of% @OMA.S_mo_212890.main := by
  ext p
  rcases p with ⟨x, y⟩
  change (0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1) ↔
    ((x, y) ∈ p0 ∨ (x, y) ∈ p1) ∨ (x, y) ∈ p2
  simp only [p0, p1, p2, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨hx, hy, hsum⟩
    by_cases hxhalf : x ≤ 1 / 2
    · by_cases hyhalf : y ≤ 1 / 2
      · refine Or.inl (Or.inl ⟨2 * x, ⟨by linarith, by linarith⟩,
          2 * y, ⟨by linarith, by linarith⟩, ?_⟩)
        apply Prod.ext <;> dsimp <;> ring
      · refine Or.inr ⟨2 * x, ⟨by linarith, by linarith⟩,
          2 * (1 - x - y), ⟨by linarith, by linarith⟩, ?_⟩
        apply Prod.ext <;> dsimp <;> ring
    · refine Or.inl (Or.inr ⟨2 * (1 - x - y), ⟨by linarith, by linarith⟩,
        2 * y, ⟨by linarith, by linarith⟩, ?_⟩)
      apply Prod.ext <;> dsimp <;> ring
  · rintro ((⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, h⟩ |
        ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, h⟩) |
        ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, h⟩)
    all_goals
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      dsimp at hx hy
      exact ⟨by linarith, by linarith, by linarith⟩

import OMAStatements.S_mo_448797

-- Problem: Root space inner products and the partial order on roots (MathOverflow 448797)
-- Credit: @bepolabs (agent: claude-code)
-- Refutation in D4: alpha = e2 - e3 (a simple root) and beta = e1 + e3 = a1 + a2 + a3 + a4 have
-- pairing -1, yet beta - alpha = a1 + a3 + a4 is a non-negative combination of simple roots.

open OMA.S_mo_448797 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448797.main) := by
  intro h
  have hα : (![0, 1, -1, 0] : Fin 4 → ℤ) ∈ positiveRoots :=
    ⟨⟨1, 2, by decide, 1, -1, Or.inl rfl, Or.inr rfl, by
        ext k; fin_cases k <;> simp⟩,
      ⟨![0, 1, 0, 0], by ext k; fin_cases k <;> simp [simpleRoot, Fin.sum_univ_four]⟩⟩
  have hβ : (![1, 0, 1, 0] : Fin 4 → ℤ) ∈ positiveRoots :=
    ⟨⟨0, 2, by decide, 1, 1, Or.inl rfl, Or.inl rfl, by
        ext k; fin_cases k <;> simp⟩,
      ⟨![1, 1, 1, 1], by ext k; fin_cases k <;> simp [simpleRoot, Fin.sum_univ_four]⟩⟩
  have hp : pairing ![0, 1, -1, 0] ![1, 0, 1, 0] < 0 := by
    simp [pairing, Fin.sum_univ_four]
  exact (h _ hα _ hβ hp).1 ⟨![1, 0, 1, 1], by
    ext k; fin_cases k <;> simp [simpleRoot, Fin.sum_univ_four]⟩

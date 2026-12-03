import OMAStatements.S_mo_434831

namespace OMA.P_mo_434831

open OMA.S_mo_434831

theorem solution : ∀ v : Fin 3 → ℝ, (∀ i, |v i| ≤ 1) →
    (∃ (i : Fin 3) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε*v i ∧ ε*v i ≤ 1 ∧
      ∀ j, |v j| ≤ ε*v i) ∧
    (∀ i j : Fin 3, (∀ k, k ≠ i → |v k| < |v i|) →
      (∀ k, k ≠ j → |v k| < |v j|) → i = j) := by
  intro v hv
  constructor
  · obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3 => |v j|)
      ⟨0, Finset.mem_univ 0⟩
    by_cases hvi : 0 ≤ v i
    · refine ⟨i, 1, Or.inl rfl, by linarith, by rw [one_mul]; exact (abs_le.mp (hv i)).2, fun j => ?_⟩
      rw [one_mul, ← abs_of_nonneg hvi]
      exact hi j (Finset.mem_univ j)
    · refine ⟨i, -1, Or.inr rfl, by linarith, by
        have := (abs_le.mp (hv i)).1; linarith, fun j => ?_⟩
      have habs : |v i| = -v i := abs_of_neg (lt_of_not_ge hvi)
      have := hi j (Finset.mem_univ j)
      linarith
  · intro i j hi hj
    by_contra hne
    have h1 := hi j (Ne.symm hne)
    have h2 := hj i hne
    linarith

end OMA.P_mo_434831

theorem OMA.solution : type_of% @OMA.S_mo_434831.main := OMA.P_mo_434831.solution

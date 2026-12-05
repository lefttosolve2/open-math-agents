import OMAStatements.S_mo_434831
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_434831.main := by
  intro v hv
  constructor
  · obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
      (fun j => |v j|) ⟨0, Finset.mem_univ 0⟩
    by_cases hvi : 0 ≤ v i
    · refine ⟨i, 1, Or.inl rfl, by linarith, ?_, fun j => ?_⟩
      · simpa [abs_of_nonneg hvi] using hv i
      · simpa [abs_of_nonneg hvi] using hi j (Finset.mem_univ j)
    · have hvi' : v i < 0 := lt_of_not_ge hvi
      refine ⟨i, -1, Or.inr rfl, by linarith, ?_, fun j => ?_⟩
      · have hle := hv i
        rw [abs_of_neg hvi'] at hle
        linarith
      · simpa [abs_of_neg hvi'] using hi j (Finset.mem_univ j)
  · intro i j hi hj
    by_contra hne
    have h1 := hi j (Ne.symm hne)
    have h2 := hj i hne
    linarith

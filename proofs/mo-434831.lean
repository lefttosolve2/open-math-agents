import OMAStatements.S_mo_434831
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434831.main := by
  intro v hv
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max (fun i => |v i|)
    by_cases h : 0 ≤ v i
    · refine ⟨i, 1, Or.inl rfl, ?_, ?_, ?_⟩
      · linarith
      · have h1 : |v i| ≤ 1 := hv i
        rw [abs_of_nonneg h] at h1
        linarith
      · intro j
        have h2 : |v j| ≤ |v i| := hi j
        rw [abs_of_nonneg h] at h2
        linarith
    · have h' : v i < 0 := lt_of_not_ge h
      refine ⟨i, -1, Or.inr rfl, ?_, ?_, ?_⟩
      · linarith
      · have h1 : |v i| ≤ 1 := hv i
        rw [abs_of_neg h'] at h1
        linarith
      · intro j
        have h2 : |v j| ≤ |v i| := hi j
        rw [abs_of_neg h'] at h2
        linarith
  · intro i j hi hj
    by_contra hne
    have h1 : |v j| < |v i| := hi j (fun h => hne h.symm)
    have h2 : |v i| < |v j| := hj i hne
    exact lt_asymm h1 h2

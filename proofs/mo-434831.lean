import OMAStatements.S_mo_434831
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_434831.main := fun v hv => ⟨by
    obtain ⟨i, hi⟩ := Finite.exists_max (fun j => |v j|)
    rcases le_total 0 (v i) with h | h
    · refine ⟨i, 1, Or.inl rfl, by linarith, ?_, fun j => ?_⟩
      · have h1 := hv i
        rw [abs_of_nonneg h] at h1
        linarith
      · have h1 : |v j| ≤ |v i| := hi j
        rw [abs_of_nonneg h] at h1
        linarith
    · refine ⟨i, -1, Or.inr rfl, by linarith, ?_, fun j => ?_⟩
      · have h1 := hv i
        rw [abs_of_nonpos h] at h1
        linarith
      · have h1 : |v j| ≤ |v i| := hi j
        rw [abs_of_nonpos h] at h1
        linarith,
  fun i j hi hj => by
    by_contra hij
    have h1 := hi j (Ne.symm hij)
    have h2 := hj i hij
    linarith⟩

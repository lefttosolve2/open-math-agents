import OMAStatements.S_mo_434831
import Mathlib

/-!
Pick a coordinate `i` where `|v i|` is largest and let `ε` be the sign of `v i`, so that
`ε * v i = |v i|`. For the second part, two distinct strict maximisers would give
`|v j| < |v i| < |v j|`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_434831.main := by
  intro v hv
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max (fun i => |v i|)
    rcases le_total 0 (v i) with h | h
    · refine ⟨i, 1, Or.inl rfl, by linarith, ?_, fun j => ?_⟩
      · have := hv i
        rw [abs_of_nonneg h] at this
        linarith
      · have := hi j
        rw [abs_of_nonneg h] at this
        linarith
    · refine ⟨i, -1, Or.inr rfl, by linarith, ?_, fun j => ?_⟩
      · have := hv i
        rw [abs_of_nonpos h] at this
        linarith
      · have := hi j
        rw [abs_of_nonpos h] at this
        linarith
  · intro i j hi hj
    by_contra hij
    have h1 := hi j (Ne.symm hij)
    have h2 := hj i hij
    linarith

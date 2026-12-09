import OMAStatements.S_mse_1383458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1383458.main := by
  intro α A B C h1 h2
  subst h2
  ext x
  constructor
  · intro hx
    refine ⟨Or.inl hx, fun hb => ?_⟩
    have hab : x ∈ A ∩ B := ⟨hx, hb⟩
    rw [h1] at hab
    exact (Set.mem_empty_iff_false x).mp hab
  · rintro ⟨hx | hx, hnb⟩
    · exact hx
    · exact absurd hx hnb

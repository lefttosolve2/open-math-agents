import OMAStatements.S_mse_1482632
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1482632.main := by
  rintro a φ hm hφ ⟨M, hM⟩ ⟨m, hm'⟩
  rcases hm with h | h
  · refine ⟨⟨M, ?_⟩, ⟨a 0, ?_⟩⟩
    · rintro _ ⟨n, rfl⟩
      exact (h (hφ.id_le n)).trans (hM (Set.mem_range_self n))
    · rintro _ ⟨n, rfl⟩
      exact h (Nat.zero_le n)
  · refine ⟨⟨a 0, ?_⟩, ⟨m, ?_⟩⟩
    · rintro _ ⟨n, rfl⟩
      exact h (Nat.zero_le n)
    · rintro _ ⟨n, rfl⟩
      exact (hm' (Set.mem_range_self n)).trans (h (hφ.id_le n))

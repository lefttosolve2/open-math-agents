import OMAStatements.S_mse_9335
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_9335.main := by
  intro α A B
  ext x
  simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_union, exists_prop]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    obtain ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ := hc
    obtain ⟨k, hk, hx⟩ := h (max n m)
    rcases hx with hx | hx
    · exact hn k (le_trans (le_max_left _ _) hk) hx
    · exact hm k (le_trans (le_max_right _ _) hk) hx
  · rintro (h | h) n
    · obtain ⟨k, hk, hx⟩ := h n
      exact ⟨k, hk, Or.inl hx⟩
    · obtain ⟨k, hk, hx⟩ := h n
      exact ⟨k, hk, Or.inr hx⟩

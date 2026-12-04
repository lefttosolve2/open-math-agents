import OMAStatements.S_oeis_a234316
import Mathlib
theorem OMA.solution : type_of% @OMA.S_oeis_a234316.main := by
  intro h n hn
  obtain ⟨p, q, hp, hq, hs⟩ := h n hn
  unfold OMA.S_oeis_a234316.row
  rw [Finset.length_sort]
  apply Finset.card_pos.mpr
  rcases le_total n p with h1 | h1
  · exact ⟨p, by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨h1, by omega⟩, hp, ?_⟩
      have : 2 * n - p = q := by omega
      rw [this]; exact hq⟩
  · exact ⟨q, by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, hq, ?_⟩
      have : 2 * n - q = p := by omega
      rw [this]; exact hp⟩

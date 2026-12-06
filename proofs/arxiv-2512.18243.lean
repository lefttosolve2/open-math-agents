import OMAStatements.S_arxiv_2512_18243
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_18243.main := by
  intro d _ C R S height hray hterminal hsingular w hw hw2 u hu hex
  obtain ⟨a, ha, rfl⟩ := hex
  have hu' := hsingular hu
  have hmem : ∀ v, v ∈ C → height v ≤ 1 → v = 0 ∨ v ∈ R := by
    intro v hv hle
    have : v ∈ ({v | v ∈ C ∧ height v ≤ 1} : Set _) := ⟨hv, hle⟩
    rw [hterminal] at this
    simpa using this
  have h1 : 1 < height u := by
    by_contra h
    push_neg at h
    apply hu'.2
    rcases hmem u hu'.1 h with h0 | hR
    · exact Or.inl h0
    · exact Or.inr hR
  rw [map_add] at hw2
  have hle : height a ≤ 1 := by linarith
  rcases hmem a ha hle with h0 | hR
  · rw [h0, add_zero]
  · have := hray a hR
    linarith

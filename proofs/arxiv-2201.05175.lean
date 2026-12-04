import OMAStatements.S_arxiv_2201_05175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_05175.main := by
  intro σ n j hS hA i
  have hA1 := hA (i - 1)
  have hA2 := hA i
  have hA3 := hA (i + 1)
  have hS1 := hS i
  have hS2 := hS (i + 1)
  rw [sub_add_cancel] at hA1
  obtain ⟨hj1, hj1a, hj1b⟩ := hA1
  obtain ⟨hj2, hj2a, hj2b⟩ := hA2
  obtain ⟨hj3, hj3a, hj3b⟩ := hA3
  obtain ⟨hn1, hor1, hp1⟩ := hS1
  obtain ⟨hn2, hor2, hp2⟩ := hS2
  have hu1 : OMA.S_arxiv_2201_05175.update n j i = n i + j (i - 1) - j i := rfl
  have hu2 : OMA.S_arxiv_2201_05175.update n j (i + 1)
      = n (i + 1) + j i - j (i + 1) := by
    unfold OMA.S_arxiv_2201_05175.update
    rw [add_sub_cancel_right]
  refine ⟨?_, ?_, ?_⟩
  · rw [hu1]
    rcases hj1 with h1 | h1 <;> rcases hj2 with h2 | h2 <;> omega
  · rw [hu1, hu2]
    rcases hj1 with h1 | h1 <;> rcases hj2 with h2 | h2 <;>
      rcases hj3 with h3 | h3 <;> omega
  · rw [hu1, ← hp1, ZMod.intCast_eq_intCast_iff_dvd_sub]
    have h2 : ((2 : ℕ) : ℤ) = 2 := rfl
    rw [h2]
    rcases hj1 with h1 | h1 <;> rcases hj2 with h2 | h2 <;> omega

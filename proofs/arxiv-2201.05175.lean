import OMAStatements.S_arxiv_2201_05175
import Mathlib



theorem OMA.solution : type_of% @OMA.S_arxiv_2201_05175.main := by
  intro σ n j hS hA i
  obtain ⟨h0, h2, hpar⟩ := hS i
  obtain ⟨h0', h2', hpar'⟩ := hS (i + 1)
  obtain ⟨hj, hj1, hj2⟩ := hA i
  have hAp := hA (i - 1)
  rw [sub_add_cancel] at hAp
  obtain ⟨hjp, hjp1, hjp2⟩ := hAp
  obtain ⟨hjn, hjn1, hjn2⟩ := hA (i + 1)
  show 0 ≤ n i + j (i - 1) - j i ∧ (2 ≤ n i + j (i - 1) - j i
      ∨ 2 ≤ n (i + 1) + j (i + 1 - 1) - j (i + 1))
    ∧ ((n i + j (i - 1) - j i : ℤ) : ZMod 2) = σ i
  rw [add_sub_cancel_right]
  have a1 : 1 < n i ∨ j i = -1 := by
    by_cases h : n i ≤ 1
    · exact Or.inr (hj1 h)
    · exact Or.inl (by omega)
  have a2 : 1 < n (i + 1) ∨ j i = 1 := by
    by_cases h : n (i + 1) ≤ 1
    · exact Or.inr (hj2 h)
    · exact Or.inl (by omega)
  have a3 : 1 < n i ∨ j (i - 1) = 1 := by
    by_cases h : n i ≤ 1
    · exact Or.inr (hjp2 h)
    · exact Or.inl (by omega)
  have a4 : 1 < n (i + 1) ∨ j (i + 1) = -1 := by
    by_cases h : n (i + 1) ≤ 1
    · exact Or.inr (hjn1 h)
    · exact Or.inl (by omega)
  refine ⟨by omega, by omega, ?_⟩
  have key : ((j (i - 1) - j i : ℤ) : ZMod 2) = 0 := by
    rcases hj with h | h <;> rcases hjp with h' | h' <;> rw [h, h'] <;> decide
  have e : ((n i + j (i - 1) - j i : ℤ) : ZMod 2)
      = (n i : ZMod 2) + ((j (i - 1) - j i : ℤ) : ZMod 2) := by
    push_cast
    ring
  rw [e, key, add_zero, hpar]

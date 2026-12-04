import OMAStatements.S_arxiv_1910_05932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_05932.main := by
  intro Γ _ _ _ U hU
  by_contra hcon
  simp only [not_or, not_exists, not_and, not_not] at hcon
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcon
  have dbl : ∀ γ, γ ∈ U → γ + γ ∈ U := by
    intro γ hγ; by_contra h; exact h3 γ h hγ
  have hneg : ∀ x ∈ U, 0 ≤ x := by
    intro x hx
    by_contra hlt
    push Not at hlt
    apply h1 x hlt
    intro y hy
    have hm : min (x + x) (y + y) ∈ U := by
      rcases min_choice (x + x) (y + y) with h | h <;> rw [h]
      · exact dbl x hx
      · exact dbl y hy
    apply hU _ hm
    rcases le_total x y with h | h
    · exact (min_le_left _ _).trans (by simpa [add_comm] using add_le_add_right h x)
    · exact (min_le_right _ _).trans (by simpa [add_comm] using add_le_add_left h y)
  have hpos : ∀ p : Γ, 0 < p → p ∈ U := by
    intro p hp
    by_contra hpU
    apply h1 (-p) (neg_neg_of_pos hp)
    intro x hx
    by_contra hz
    have hmU : max (x + -p) p ∉ U := by
      rcases max_choice (x + -p) p with h | h <;> rw [h]
      · exact hz
      · exact hpU
    apply h2 _ hmU
    apply hU _ hx
    have : x = (x + -p) + p := by abel
    calc x = (x + -p) + p := this
      _ ≤ max (x + -p) p + max (x + -p) p := add_le_add (le_max_left _ _) (le_max_right _ _)
  by_cases h0 : (0 : Γ) ∈ U
  · apply h5
    ext x
    simp only [Set.mem_Ici]
    exact ⟨hneg x, fun hx => hU hx h0⟩
  · apply h4
    ext x
    simp only [Set.mem_Ioi]
    refine ⟨fun hx => lt_of_le_of_ne (hneg x hx) (fun h => h0 (h ▸ hx)), hpos x⟩

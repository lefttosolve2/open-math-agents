import OMAStatements.S_arxiv_1910_05932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_05932.main := by
  intro Γ _ _ _ U hU
  by_contra hcon
  have h1 : ∀ γ : Γ, γ < 0 → ∃ x ∈ U, x + γ ∉ U := by
    intro γ hγ
    by_contra h
    push_neg at h
    exact hcon (Or.inl ⟨γ, hγ, h⟩)
  have h2 : ∀ γ : Γ, γ ∉ U → γ + γ ∉ U :=
    fun γ hγ h => hcon (Or.inr (Or.inl ⟨γ, hγ, h⟩))
  have h3 : ∀ γ : Γ, γ ∈ U → γ + γ ∈ U := by
    intro γ hγ
    by_contra h
    exact hcon (Or.inr (Or.inr (Or.inl ⟨γ, h, hγ⟩)))
  have h4 : U ≠ Set.Ioi 0 := fun h => hcon (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have h5 : U ≠ Set.Ici 0 := fun h => hcon (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hneg : ∀ γ : Γ, γ < 0 → γ ∉ U := by
    intro γ hγ hγU
    obtain ⟨x, hxU, hx⟩ := h1 γ hγ
    apply hx
    rcases le_total x γ with hle | hle
    · exact hU (add_le_add le_rfl hle : x + x ≤ x + γ) (h3 x hxU)
    · exact hU (add_le_add hle le_rfl : γ + γ ≤ x + γ) (h3 γ hγU)
  have hpos : ∀ γ : Γ, 0 < γ → γ ∈ U := by
    intro γ hγ
    by_contra hγU
    obtain ⟨x, hxU, hx⟩ := h1 (-γ) (neg_lt_zero.2 hγ)
    have hxy : x = (x + -γ) + γ := by abel
    rcases le_total (x + -γ) γ with hle | hle
    · have hle2 : x ≤ γ + γ := by
        calc x = (x + -γ) + γ := hxy
          _ ≤ γ + γ := add_le_add hle le_rfl
      exact h2 γ hγU (hU hle2 hxU)
    · have hle2 : x ≤ (x + -γ) + (x + -γ) := by
        calc x = (x + -γ) + γ := hxy
          _ ≤ (x + -γ) + (x + -γ) := add_le_add le_rfl hle
      exact h2 (x + -γ) hx (hU hle2 hxU)
  by_cases h0 : (0 : Γ) ∈ U
  · apply h5
    ext z
    simp only [Set.mem_Ici]
    constructor
    · intro hz
      by_contra hlt
      exact hneg z (not_le.1 hlt) hz
    · intro hz
      rcases hz.eq_or_lt with h | h
      · rw [← h]; exact h0
      · exact hpos z h
  · apply h4
    ext z
    simp only [Set.mem_Ioi]
    constructor
    · intro hz
      by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with h | h
      · rw [h] at hz; exact h0 hz
      · exact hneg z h hz
    · exact hpos z

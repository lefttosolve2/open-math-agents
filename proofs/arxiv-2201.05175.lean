import OMAStatements.S_arxiv_2201_05175

namespace OMA.P_arxiv_2201_05175
open OMA.S_arxiv_2201_05175

theorem solution : ∀ (σ : ℤ → ZMod 2) (n j : ℤ → ℤ),
    Sector σ n → Allowed n j → Sector σ (update n j) := by
  intro σ n j hS hA i
  have hSi := hS i
  have hSp := hS (i + 1)
  have hSm := hS (i - 1)
  have hAi := hA i
  have hAp := hA (i + 1)
  have hAm := hA (i - 1)
  rw [sub_add_cancel] at hSm hAm
  dsimp only [update]
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : i + 1 - 1 = i := by omega
    rw [h1]
    rcases hAi.1 with hj | hj <;> omega
  · have hpar : ((j (i - 1) - j i : ℤ) : ZMod 2) = 0 := by
      rcases hAm.1 with h1 | h1 <;> rcases hAi.1 with h2 | h2 <;>
      · rw [h1, h2]; decide
    have heq : (n i + j (i - 1) - j i : ℤ) = n i + (j (i - 1) - j i) := by ring
    rw [heq, Int.cast_add, hpar, add_zero, hSi.2.2]

end OMA.P_arxiv_2201_05175

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_05175.main := OMA.P_arxiv_2201_05175.solution

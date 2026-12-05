import OMAStatements.S_arxiv_2606_12482

namespace OMA.P_arxiv_2606_12482

open OMA.S_arxiv_2606_12482

theorem solution : type_of% @OMA.S_arxiv_2606_12482.main := by
  intro X I G H G' H' _ _ _ _ _ _ _ _ _ M M' W _ _ g h F₀ F₁ c₀ c₁ hbdry hact hcoc
  rcases hcoc with ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x hi
    change F₀ (g i i ⟨x, hi, hi⟩) = 1
    rw [h1 i x hi, map_one]
  · intro i j k x hi hj hk
    change M'.boundary (F₁ (h i j k ⟨x, ⟨hi, hj⟩, hk⟩)) *
      F₀ (g i j ⟨x, hi, hj⟩) * F₀ (g j k ⟨x, hj, hk⟩) = F₀ (g i k ⟨x, hi, hk⟩)
    rw [← hbdry, ← map_mul, ← map_mul, h2 i j k x hi hj hk]
  · intro i j x hi hj
    refine ⟨?_, ?_⟩
    · change F₁ (h i j j ⟨x, ⟨hi, hj⟩, hj⟩) = 1
      rw [(h3 i j x hi hj).1, map_one]
    · change F₁ (h j j i ⟨x, ⟨hj, hj⟩, hi⟩) = 1
      rw [(h3 i j x hi hj).2, map_one]
  · intro i j k l x hi hj hk hl
    change F₁ (h i j k ⟨x, ⟨hi, hj⟩, hk⟩) * F₁ (h i k l ⟨x, ⟨hi, hk⟩, hl⟩) =
      F₁ (h i j l ⟨x, ⟨hi, hj⟩, hl⟩) *
        M'.action (F₀ (g i j ⟨x, hi, hj⟩)) (F₁ (h j k l ⟨x, ⟨hj, hk⟩, hl⟩))
    rw [← hact, ← map_mul, ← map_mul, h4 i j k l x hi hj hk hl]

end OMA.P_arxiv_2606_12482

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_12482.main :=
  OMA.P_arxiv_2606_12482.solution

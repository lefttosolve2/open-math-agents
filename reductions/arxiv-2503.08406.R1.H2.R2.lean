import OMAReductions.R_arxiv_2503_08406_R1

-- Reduction arxiv-2503.08406.R1.H2.R2 of step arxiv-2503.08406.R1.H2
-- Credit: @para1lel

namespace OMA.R_arxiv_2503_08406_R1_H2_R2

open OMA.S_arxiv_2503_08406

/-- All active vertices fit on this bounded ground set, preserving the matching and deletion hypotheses. -/
def H1 : Prop := ∀ (n s : ℕ) (F : Finset (Finset (Fin n))),
  (∀ e ∈ F, e.card = 3) → HasMatchingNumber F s → IsResilient F s →
  let N := s + 2*s*(3*s+2).choose 2
  (F.biUnion id).card ≤ N ∧ ∃ G : Finset (Finset (Fin N)),
    G.card = F.card ∧ (∀ e ∈ G, e.card = 3) ∧ HasMatchingNumber G s ∧ IsResilient G s

/-- One finite extremal problem for each s, with no free ground-set parameter. -/
def H2 : Prop := ∀ s : ℕ, 2 ≤ s →
  ∀ G : Finset (Finset (Fin (s + 2*s*(3*s+2).choose 2))),
  (∀ e ∈ G, e.card = 3) → HasMatchingNumber G s → IsResilient G s →
  G.card ≤ (3*s+2).choose 3

theorem main : H1 → H2 → OMA.R_arxiv_2503_08406_R1.H2 := by
  intro compress finiteCase n s F hs _ h3 hm hr
  obtain ⟨_,G,hcard,hG,hM,hR⟩ := compress n s F h3 hm hr
  exact hcard ▸ finiteCase s hs G hG hM hR

end OMA.R_arxiv_2503_08406_R1_H2_R2

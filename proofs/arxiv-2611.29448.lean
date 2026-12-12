import OMAStatements.S_arxiv_2611_29448

-- Problem: arxiv-2611.29448
-- The complement labelling v -> q - f v is injective and preserves every edge weight |f u - f v|, so the weight set is unchanged.

open OMA.S_arxiv_2611_29448

theorem mainProof : ∀ (n q : ℕ) (G : SimpleGraph (Fin n))
    (f : Fin n → Fin (q + 1)),
    edgeCount G = q → graceful G f → graceful G (complement f) := by
  intro n q G f _ ⟨hinj, hw⟩
  refine ⟨?_, ?_⟩
  · intro a b h
    have h' := congrArg Fin.val h
    simp only [complement] at h'
    have ha := (f a).isLt
    have hb := (f b).isLt
    exact hinj (Fin.ext (by omega))
  · rw [← hw]
    unfold edgeWeights
    congr 1
    funext e
    simp only [complement]
    have h1 := (f e.1).isLt
    have h2 := (f e.2).isLt
    simp only [Nat.dist]
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29448.main := mainProof

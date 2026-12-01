import OMAStatements.S_arxiv_2611_25058

/-!
# arxiv-2611.25058, Proposition 7: symmetries of the four components

Each identity is a signed sum of the six values `f(σ(x, y, z))`, which cancel term by term after
unfolding `u₁, …, u₄` (`ring`).
-/

-- Problem: arXiv 2611.25058, Proposition 7 (components of a trilinear form)
-- Credit: @SulkBash

open OMA.S_arxiv_2611_25058

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25058.main := by
  intro V _ _ f
  refine ⟨fun x y z => ⟨?_, ?_⟩, fun x y z => ⟨?_, ?_⟩, fun x y z => ⟨?_, ?_⟩,
    fun x y z => ⟨?_, ?_⟩⟩ <;> simp only [u₁, u₂, u₃, u₄] <;> ring

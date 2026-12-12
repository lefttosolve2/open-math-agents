-- Upstream: statements/arxiv-2104.13804.lean (declaration OMA.S_arxiv_2104_13804.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_arxiv_2104_13804
import Mathlib

namespace OMA.P2104_13804

theorem main_proof :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : ι → E) (b : κ → E) (u : ι → ℝ) (projected : κ → ℝ),
    (∀ v ∈ Submodule.span ℝ (Set.range b),
      inner ℝ (∑ j, projected j • b j) v = inner ℝ (∑ i, u i • B i) v) ↔
    (Matrix.of (fun j k : κ => inner ℝ (b k) (b j))).mulVec projected =
      (Matrix.of (fun (j : κ) (i : ι) => inner ℝ (B i) (b j))).mulVec u := by
  intro E _ _ ι κ _ _ B b u projected
  have key : ∀ j, (inner ℝ (∑ k, projected k • b k) (b j) = inner ℝ (∑ i, u i • B i) (b j)) ↔
      (Matrix.of (fun j k : κ => inner ℝ (b k) (b j))).mulVec projected j =
        (Matrix.of (fun (j : κ) (i : ι) => inner ℝ (B i) (b j))).mulVec u j := by
    intro j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sum_inner, real_inner_smul_left, mul_comm]
  constructor
  · intro h
    ext j
    exact (key j).1 (h (b j) (Submodule.subset_span ⟨j, rfl⟩))
  · intro h v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact (key j).2 (congrFun h j)
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, inner_add_right, hx, hy]
    | smul c x _ hx => rw [real_inner_smul_right, real_inner_smul_right, hx]

end OMA.P2104_13804

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_13804.main := OMA.P2104_13804.main_proof

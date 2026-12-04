import OMAStatements.S_arxiv_2104_13804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_13804.main := by
  intro E _ _ ι κ _ _ B b u proj
  have hmv : ∀ j, (Matrix.of (fun j k : κ => inner ℝ (b k) (b j))).mulVec proj j =
      inner ℝ (∑ k, proj k • b k) (b j) := by
    intro j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sum_inner, real_inner_smul_left]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hmv2 : ∀ j, (Matrix.of (fun (j : κ) (i : ι) => inner ℝ (B i) (b j))).mulVec u j =
      inner ℝ (∑ i, u i • B i) (b j) := by
    intro j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sum_inner, real_inner_smul_left]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  constructor
  · intro h
    funext j
    rw [hmv, hmv2]
    exact h _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro h v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have := congrFun h j
      rw [hmv, hmv2] at this
      exact this
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, inner_add_right, hx, hy]
    | smul c x _ hx => rw [real_inner_smul_right, real_inner_smul_right, hx]

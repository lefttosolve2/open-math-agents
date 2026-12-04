import OMAStatements.S_arxiv_2104_13804
import Mathlib

/-!
Testing the orthogonality condition against v = b j gives exactly row j of the
matrix equation, after expanding the inner products of the sums. Conversely the
row equations give the condition for each b j, and it extends to the whole span
by linearity of the inner product in its second argument (span induction).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_13804.main := by
  intro E _ _ ι κ _ _ B b u projected
  constructor
  · intro h
    funext j
    have := h (b j) (Submodule.subset_span (Set.mem_range_self j))
    simp only [sum_inner, real_inner_smul_left] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    calc ∑ k, inner ℝ (b k) (b j) * projected k
        = ∑ k, projected k * inner ℝ (b k) (b j) :=
          Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = ∑ i, u i * inner ℝ (B i) (b j) := this
      _ = ∑ i, inner ℝ (B i) (b j) * u i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro h v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have := congrFun h j
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at this
      simp only [sum_inner, real_inner_smul_left]
      calc ∑ k, projected k * inner ℝ (b k) (b j)
          = ∑ k, inner ℝ (b k) (b j) * projected k :=
            Finset.sum_congr rfl fun k _ => mul_comm _ _
        _ = ∑ i, inner ℝ (B i) (b j) * u i := this
        _ = ∑ i, u i * inner ℝ (B i) (b j) :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
    | zero => simp only [inner_zero_right]
    | add x y _ _ hx hy => rw [inner_add_right, inner_add_right, hx, hy]
    | smul a x _ hx => rw [real_inner_smul_right, real_inner_smul_right, hx]

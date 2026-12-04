import OMAStatements.S_arxiv_2104_13804
import Mathlib

open OMA.S_arxiv_2104_13804

lemma real_inner_comm_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : inner ℝ x y = inner ℝ y x := by
  rw [real_inner_comm]

lemma real_inner_smul_right_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) (x y : E) : inner ℝ x (r • y) = r * inner ℝ x y := by
  simp [inner_smul_right]

lemma real_inner_zero_left_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : inner ℝ 0 x = 0 := by
  rw [real_inner_comm_aux, inner_zero_right]

lemma real_inner_add_left_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z : E) : inner ℝ (x + y) z = inner ℝ x z + inner ℝ y z := by
  rw [real_inner_comm_aux (x + y) z, inner_add_right,
    real_inner_comm_aux z x, real_inner_comm_aux z y]

lemma real_inner_smul_left_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) (x y : E) : inner ℝ (r • x) y = inner ℝ x y * r := by
  rw [real_inner_comm_aux (r • x) y, real_inner_smul_right_aux,
    real_inner_comm_aux y x, mul_comm]

def innerLeftAddHom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) : E →+ ℝ where
  toFun x := inner ℝ x v
  map_zero' := real_inner_zero_left_aux v
  map_add' x y := real_inner_add_left_aux x y v

@[simp]
lemma innerLeftAddHom_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v x : E) : innerLeftAddHom v x = inner ℝ x v := rfl

lemma real_inner_fintype_sum_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} [Fintype α] (c : α → ℝ) (f : α → E) (v : E) :
    inner ℝ (∑ a, c a • f a) v = ∑ a, inner ℝ (f a) v * c a := by
  rw [← innerLeftAddHom_apply v (∑ a, c a • f a), map_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [innerLeftAddHom_apply, real_inner_smul_left_mul]

lemma mulVec_of_eq {α β : Type*} [Fintype β] (f : α → β → ℝ) (v : β → ℝ) (a : α) :
    (Matrix.of f).mulVec v a = ∑ b : β, f a b * v b := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]

def eqInnerSubmodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : Submodule ℝ E where
  carrier := {v : E | inner ℝ x v = inner ℝ y v}
  add_mem' := by
    intro a b ha hb
    change inner ℝ x a = inner ℝ y a at ha
    change inner ℝ x b = inner ℝ y b at hb
    change inner ℝ x (a + b) = inner ℝ y (a + b)
    rw [inner_add_right, inner_add_right, ha, hb]
  zero_mem' := by
    change inner ℝ x 0 = inner ℝ y 0
    rw [inner_zero_right, inner_zero_right]
  smul_mem' := by
    intro c a ha
    change inner ℝ x a = inner ℝ y a at ha
    change inner ℝ x (c • a) = inner ℝ y (c • a)
    rw [real_inner_smul_right_aux, real_inner_smul_right_aux, ha]

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_13804.main := by
  intro E _ _ ι κ _ _ B b u projected
  constructor
  · intro h
    funext j
    have hj : inner ℝ (∑ k, projected k • b k) (b j) = inner ℝ (∑ i, u i • B i) (b j) := by
      apply h
      apply Submodule.subset_span
      exact ⟨j, rfl⟩
    rw [real_inner_fintype_sum_left projected b (b j),
      real_inner_fintype_sum_left u B (b j)] at hj
    rw [mulVec_of_eq, mulVec_of_eq]
    exact hj
  · intro h
    have hle : Submodule.span ℝ (Set.range b) ≤
        eqInnerSubmodule (∑ j, projected j • b j) (∑ i, u i • B i) := by
      rw [Submodule.span_le]
      rintro v ⟨j, rfl⟩
      change inner ℝ (∑ k, projected k • b k) (b j) = inner ℝ (∑ i, u i • B i) (b j)
      have hj : (Matrix.of (fun j k : κ => inner ℝ (b k) (b j))).mulVec projected j =
          (Matrix.of (fun (j : κ) (i : ι) => inner ℝ (B i) (b j))).mulVec u j :=
        congrFun h j
      rw [mulVec_of_eq, mulVec_of_eq] at hj
      rw [real_inner_fintype_sum_left projected b (b j),
        real_inner_fintype_sum_left u B (b j)]
      exact hj
    intro v hv
    exact hle hv

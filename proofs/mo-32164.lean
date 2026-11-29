import OMAStatements.S_mo_32164
import Mathlib

/-!
# The centre of the indefinite orthogonal group O(m,n) is {1, -1}

AI-assisted (Claude). Credit @timlantin.

Proof sketch. Let A be central in O(m,n), with Gram matrix diagonal w, w = +-1.
1. The diagonal sign matrices (one entry -1, the rest 1) lie in O(m,n); commuting
   with all of them forces A to be diagonal.
2. For i ≠ j the matrix which is the identity outside the {i,j} block and equals a
   rotation (3/5, -4/5; 4/5, 3/5) (equal signs) or a boost (5/4, 3/4; 3/4, 5/4)
   (opposite signs) on that block lies in O(m,n) and has nonzero (i,j) entry, so the
   diagonal entries of A at i and j agree.  Hence A = c • 1.
3. The (k,k) entry of the orthogonality equation gives c * c = 1, so c = 1 or c = -1.
-/

namespace OMA.P32164

open Matrix

/-- The off-identity part of the block matrix on `{i, j}`. -/
def N {ι : Type*} [DecidableEq ι] (i j : ι) (a b c d : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun x y =>
    if x = i then (if y = i then a - 1 else if y = j then b else 0)
    else if x = j then (if y = i then c else if y = j then d - 1 else 0)
    else 0

theorem signOrth {ι : Type*} [Fintype ι] [DecidableEq ι] (w s : ι → ℝ)
    (hs : ∀ x, s x * s x = 1) :
    (Matrix.diagonal s).transpose * Matrix.diagonal w * Matrix.diagonal s
      = Matrix.diagonal w := by
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  linear_combination (w x) * hs x

theorem orthN {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (i j : ι) (hij : i ≠ j)
    (a b c d : ℝ) (h1 : w i * a ^ 2 + w j * c ^ 2 = w i)
    (h2 : w i * a * b + w j * c * d = 0) (h3 : w i * b ^ 2 + w j * d ^ 2 = w j) :
    (1 + N i j a b c d).transpose * Matrix.diagonal w * (1 + N i j a b c d)
      = Matrix.diagonal w := by
  have key : ∀ x y, ((N i j a b c d).transpose * Matrix.diagonal w * N i j a b c d) x y
      = N i j a b c d i x * w i * N i j a b c d i y
        + N i j a b c d j x * w j * N i j a b c d j y := by
    intro x y
    rw [Matrix.mul_apply]
    have h := Finset.sum_eq_add (s := Finset.univ)
      (f := fun k => ((N i j a b c d).transpose * Matrix.diagonal w) x k * N i j a b c d k y)
      i j hij (by intro k _ hk; simp [N, hk.1, hk.2]) (by simp) (by simp)
    rw [h]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  have e : (1 + N i j a b c d).transpose * Matrix.diagonal w * (1 + N i j a b c d)
      = Matrix.diagonal w + Matrix.diagonal w * N i j a b c d
        + (N i j a b c d).transpose * Matrix.diagonal w
        + (N i j a b c d).transpose * Matrix.diagonal w * N i j a b c d := by
    simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one]
    abel
  rw [e]
  ext x y
  simp only [Matrix.add_apply, key, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.transpose_apply]
  simp only [N, Matrix.of_apply, Matrix.diagonal_apply, if_true, hij, hij.symm, if_false]
  split_ifs <;> subst_vars <;>
    first
      | contradiction
      | ring1
      | linear_combination h1
      | linear_combination h2
      | linear_combination h3
      | (exfalso; simp_all)

theorem center {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ)
    (hw : ∀ x, w x = 1 ∨ w x = -1) (A : Matrix ι ι ℝ) :
    (A.transpose * Matrix.diagonal w * A = Matrix.diagonal w ∧
      ∀ B : Matrix ι ι ℝ, B.transpose * Matrix.diagonal w * B = Matrix.diagonal w →
        A * B = B * A) ↔ A = 1 ∨ A = -1 := by
  constructor
  · rintro ⟨hA, hc⟩
    have hdiag : ∀ x k, x ≠ k → A x k = 0 := by
      intro x k hxk
      have h := hc (Matrix.diagonal fun y => if y = k then (-1 : ℝ) else 1)
        (signOrth w _ (by intro y; split_ifs <;> norm_num))
      have h2 := congrFun (congrFun h x) k
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h2
      simp only [if_true, hxk, if_false] at h2
      linarith
    have heq : ∀ i j, A i i = A j j := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      obtain ⟨a, b, c, d, hb, h1, h2, h3⟩ : ∃ a b c d : ℝ, b ≠ 0 ∧
          w i * a ^ 2 + w j * c ^ 2 = w i ∧ w i * a * b + w j * c * d = 0 ∧
          w i * b ^ 2 + w j * d ^ 2 = w j := by
        rcases hw i with hi | hi <;> rcases hw j with hj | hj
        · refine ⟨3/5, -4/5, 4/5, 3/5, by norm_num, ?_, ?_, ?_⟩ <;> rw [hi, hj] <;> norm_num
        · refine ⟨5/4, 3/4, 3/4, 5/4, by norm_num, ?_, ?_, ?_⟩ <;> rw [hi, hj] <;> norm_num
        · refine ⟨5/4, 3/4, 3/4, 5/4, by norm_num, ?_, ?_, ?_⟩ <;> rw [hi, hj] <;> norm_num
        · refine ⟨3/5, -4/5, 4/5, 3/5, by norm_num, ?_, ?_, ?_⟩ <;> rw [hi, hj] <;> norm_num
      have h := hc (1 + N i j a b c d) (orthN w i j hij a b c d h1 h2 h3)
      have h4 := congrFun (congrFun h i) j
      have e1 : (A * (1 + N i j a b c d)) i j = A i i * b := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp [N, hij, Ne.symm hij]
        · intro k _ hk
          simp [hdiag i k hk.symm]
        · simp
      have e2 : ((1 + N i j a b c d) * A) i j = b * A j j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [N, hij, Ne.symm hij]
        · intro k _ hk
          simp [hdiag k j hk]
        · simp
      rw [e1, e2] at h4
      exact mul_right_cancel₀ hb (by linarith)
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨k⟩⟩
    · left
      ext x
      exact isEmptyElim x
    · obtain ⟨c, hAc⟩ : ∃ c : ℝ, A = Matrix.diagonal fun _ => c := by
        refine ⟨A k k, ?_⟩
        ext x y
        by_cases hxy : x = y
        · subst hxy
          simp [heq x k]
        · simp [hxy, hdiag x y hxy]
      subst hAc
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal] at hA
      have h5 := congrFun (congrFun hA k) k
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h5
      have hc2 : c * c = 1 := by
        rcases hw k with h | h <;> rw [h] at h5 <;> nlinarith
      rcases mul_self_eq_one_iff.mp hc2 with h | h
      · left
        rw [h]
        exact Matrix.diagonal_one
      · right
        rw [h]
        ext x y
        by_cases hxy : x = y
        · subst hxy
          simp
        · simp [hxy]
  · rintro (rfl | rfl)
    · simp
    · simp

end OMA.P32164

theorem OMA.solution : type_of% @OMA.S_mo_32164.main := by
  intro m n hmn
  refine ⟨?_, ?_⟩
  · ext A
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact OMA.P32164.center _ (by rintro (x | x) <;> simp) A
  · intro h
    have hne : Nonempty (Fin m ⊕ Fin n) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨Sum.inr ⟨0, by omega⟩⟩
      · exact ⟨Sum.inl ⟨0, hm⟩⟩
    obtain ⟨k⟩ := hne
    have h6 := congrFun (congrFun h k) k
    rw [Matrix.neg_apply, Matrix.one_apply_eq] at h6
    norm_num at h6

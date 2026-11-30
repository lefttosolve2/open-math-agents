import OMAStatements.S_arxiv_2611_27838
import Mathlib

/-!
arXiv 2611.27838, Lemma 5.3: a complex orthogonal matrix is unitary iff real.
If both the transpose and the conjugate transpose are left inverses of A they
coincide, so each entry equals its conjugate. Conversely real entries make the
conjugate transpose equal to the transpose.

AI-assisted (Claude). Credit @timlantin.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27838.main := by
  intro n A _ hT
  constructor
  · intro hH i j
    have e : A.conjTranspose = A.transpose :=
      (Matrix.inv_eq_left_inv hH).symm.trans (Matrix.inv_eq_left_inv hT)
    have h := congrArg Complex.im (congrFun (congrFun e j) i)
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def,
      Complex.conj_im] at h
    linarith
  · intro h
    have e : A.conjTranspose = A.transpose := by
      ext i j
      rw [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      apply Complex.ext
      · simp
      · simp [h j i]
    rw [e]
    exact hT
